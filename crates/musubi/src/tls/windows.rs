//! TLS keys and authorization on Windows, where a new file inherits its parent's ACL.

use std::fs::OpenOptions;
use std::io::{self, Read as _, Write as _};
use std::os::windows::fs::OpenOptionsExt as _;
use std::path::Path;

use anyhow::Context as _;
use windows_sys::Win32::Foundation::{GENERIC_READ, GENERIC_WRITE};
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

pub(super) fn private_tempfile(dir: &Path) -> anyhow::Result<tempfile::NamedTempFile> {
    // No reader may open the empty file while it still has inherited permissions.
    let tmp = tempfile::Builder::new().make_in(dir, |path| {
        OpenOptions::new()
            .write(true)
            .create_new(true)
            .access_mode(GENERIC_READ | GENERIC_WRITE | WRITE_DAC)
            .share_mode(0)
            .open(path)
    })?;
    private_fs::harden(tmp.as_file()).context("restricting TLS state to this Windows user")?;
    Ok(tmp)
}

pub(super) fn write_private(path: &Path, contents: &[u8]) -> anyhow::Result<()> {
    let dir = path.parent().context("missing TLS state directory")?;
    let mut tmp = private_tempfile(dir)?;
    tmp.write_all(contents)?;
    // Close the exclusive handle before renaming the now-private file.
    tmp.into_temp_path()
        .persist(path)
        .with_context(|| format!("writing {path:?}"))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::{self, File};

    #[test]
    fn tls_state_is_private_after_creation_replacement_and_import() -> anyhow::Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("credentials.json");
        for contents in [b"one", b"two"] {
            write_private(&path, contents)?;
            private_fs::verify(&File::open(&path)?)?;
            assert_eq!(read_private(&path)?, contents);
        }
        fs::remove_file(&path)?;
        fs::write(&path, b"old")?;
        assert_eq!(read_private(&path)?, b"old");
        private_fs::verify(&File::open(&path)?)?;
        fs::hard_link(&path, dir.path().join("alias"))?;
        assert!(read_private(&path).is_err());
        Ok(())
    }
}
