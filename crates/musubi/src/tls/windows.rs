//! TLS keys and authorization on Windows, with an explicit owner and ACL.

use std::fs::OpenOptions;
use std::io::{self, Read as _, Write as _};
use std::os::windows::fs::OpenOptionsExt as _;
use std::path::Path;

use anyhow::Context as _;
use windows_sys::Win32::Foundation::GENERIC_READ;
use windows_sys::Win32::Storage::FileSystem::{FILE_FLAG_OPEN_REPARSE_POINT, WRITE_DAC};

pub(super) fn read_private(path: impl AsRef<Path>) -> io::Result<Vec<u8>> {
    let mut file = OpenOptions::new()
        .read(true)
        .access_mode(GENERIC_READ | WRITE_DAC)
        .custom_flags(FILE_FLAG_OPEN_REPARSE_POINT)
        .open(path)?;
    // Check on every open, including files copied from a backup. Only repair access on
    // a regular, singly linked file owned by this user, through the handle we read from.
    match private_fs::verify(&file) {
        Ok(()) => {}
        Err(private_fs::Error::InsecureAcl) => {
            private_fs::harden(&file).map_err(io::Error::other)?;
        }
        Err(err) => return Err(io::Error::other(err)),
    }
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

/// Bind the directory first so the file closes before directory cleanup on early returns.
pub(super) fn private_tempfile(
    dir: &Path,
) -> anyhow::Result<(
    tempfile::TempDir,
    tempfile::NamedTempFile<private_fs::PrivateFile>,
)> {
    // An elevated process can default to group ownership. Set the user and ACL at creation
    // inside a fresh private directory, even if the TLS directory has inherited permissions.
    // Keep the staging directory on the same volume for the final rename.
    let staging = dir
        .canonicalize()
        .and_then(tempfile::tempdir_in)
        .with_context(|| format!("creating temporary TLS files in {dir:?}"))?;
    let parent = staging.path().join("private");
    let file = private_fs::PrivateDir::ensure(&parent)
        .and_then(|private| private.create("state"))
        .with_context(|| {
            format!("protecting TLS files in {dir:?} (requires a local drive with ACLs)")
        })?;
    let path = tempfile::TempPath::try_from_path(parent.join("state"))?;
    Ok((staging, tempfile::NamedTempFile::from_parts(file, path)))
}

pub(super) fn write_private(path: &Path, contents: &[u8]) -> anyhow::Result<()> {
    let dir = path.parent().context("missing TLS state directory")?;
    let (_staging, mut tmp) = private_tempfile(dir)?;
    tmp.write_all(contents)?;
    tmp.into_temp_path()
        .persist(path)
        .with_context(|| format!("writing {path:?}"))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::{self, File};
    use std::process::Command;

    #[test]
    fn tls_state_is_private_after_creation_replacement_and_import() -> anyhow::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("credentials.json");
        for contents in [b"one", b"two"] {
            write_private(&path, contents)?;
            assert_eq!(fs::read_dir(dir.path())?.count(), 1);
            private_fs::verify(&File::open(&path)?)?;
            assert_eq!(read_private(&path)?, contents);
        }
        // Simulate a copy with a broader ACL, keeping the user as owner even when elevated.
        let status = Command::new("icacls")
            .arg(&path)
            .args(["/grant", "*S-1-5-11:R"])
            .status()?;
        assert!(status.success());
        assert!(matches!(
            private_fs::verify(&File::open(&path)?),
            Err(private_fs::Error::InsecureAcl)
        ));
        assert_eq!(read_private(&path)?, b"two");
        private_fs::verify(&File::open(&path)?)?;
        fs::hard_link(&path, dir.path().join("alias"))?;
        assert!(read_private(&path).is_err());
        Ok(())
    }

    #[test]
    fn import_checks_whichever_owner_windows_assigns_by_default() -> anyhow::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("import.json");
        fs::write(&path, b"old")?;
        match private_fs::verify(&File::open(&path)?) {
            Err(private_fs::Error::OwnerMismatch) => {
                assert!(read_private(&path).is_err());
                assert!(matches!(
                    private_fs::verify(&File::open(&path)?),
                    Err(private_fs::Error::OwnerMismatch)
                ));
            }
            Ok(()) | Err(private_fs::Error::InsecureAcl) => {
                assert_eq!(read_private(&path)?, b"old");
                private_fs::verify(&File::open(&path)?)?;
            }
            Err(err) => return Err(err.into()),
        }
        Ok(())
    }
}
