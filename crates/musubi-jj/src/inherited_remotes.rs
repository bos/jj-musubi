//! Git configuration inherited by a prospective clone, read before its directory exists.

use std::collections::BTreeMap;
use std::path::Path;
use std::path::PathBuf;

use gix::config::File;
use gix::config::Source;
use gix::config::file::Metadata;
use gix::config::file::init;

use crate::remote_url::JoinRemotes;
use crate::remote_url::Remote;
use crate::remote_url::without_credentials;

/// Reads the system and user Git configuration for a new colocated copy.
/// Conditional includes use its prospective Git directory, not the caller's repository.
/// No files or directories are created.
///
/// Git matches a `gitdir:` condition against the Git directory as written and as resolved, so
/// the includes that apply under either spelling apply here: a remote an include gives counts
/// if it is given when the path is read either way, the resolved path's first. gix resolves
/// symbolic links itself but not a Windows short name such as `RUNNER~1`, which Git reports
/// in full.
pub fn read(git_dir: &Path) -> Result<JoinRemotes, String> {
    let git_dir = std::path::absolute(git_dir).map_err(|err| err.to_string())?;
    // The resolved spelling first: the clone is made there (`dunce::canonicalize`), where git
    // reads its config.
    let mut spellings = vec![];
    spellings.extend(resolved(&git_dir).filter(|real| *real != git_dir));
    spellings.push(git_dir.clone());
    let home = gix::path::env::home_dir();
    let paths: Vec<Metadata> = [
        Source::GitInstallation,
        Source::System,
        Source::Git,
        Source::User,
    ]
    .into_iter()
    .filter_map(|source| {
        let path = source.storage_location(&mut |name| std::env::var_os(name))?;
        path.is_file().then(|| Metadata::from(source).at(path))
    })
    .collect();
    let load = |git_dir: &Path, branch: &str| -> Result<File, String> {
        let branch = gix::refs::FullName::try_from(format!("refs/heads/{branch}"))
            .map_err(|err| err.to_string())?;
        let options = init::Options {
            includes: gix::config::file::includes::Options::follow(
                gix::config::path::interpolate::Context {
                    home_dir: home.as_deref(),
                    git_install_dir: gix::path::env::installation_config_prefix(),
                    home_for_user: Some(gix::config::path::interpolate::home_for_user),
                },
                gix::config::file::includes::conditional::Context {
                    git_dir: Some(git_dir),
                    branch_name: Some(branch.as_ref()),
                },
            ),
            ..Default::default()
        };
        // Git commands and jj init run without repository-scoped GIT_CONFIG_COUNT and
        // GIT_CONFIG_PARAMETERS overrides (git_command::REPOSITORY_ENV).
        Ok(File::from_paths_metadata(paths.iter().cloned(), options)
            .map_err(|err| format!("{err:#}"))?
            .unwrap_or_default())
    };
    // jj initializes Git with gix: HEAD starts at main, then init.defaultBranch can
    // select another unborn branch. Resolve onbranch includes for the resulting HEAD.
    let configs = spellings
        .iter()
        .map(|git_dir| {
            let initial = load(git_dir, "main")?;
            let branch = initial.string("init.defaultBranch");
            let branch = branch.as_ref().map(|value| String::from_utf8_lossy(value));
            Ok(match branch.as_deref() {
                Some(branch) if branch != "main" => load(git_dir, branch)?,
                _ => initial,
            })
        })
        .collect::<Result<Vec<File>, String>>()?;
    Ok(from_configs(&configs))
}

/// `git_dir` with the part of it that exists resolved, as git does for the directory of a
/// repository that exists: symbolic links, and on Windows a short name like `RUNNER~1`, are
/// replaced by what they name. Where nothing does, there is no other spelling.
fn resolved(git_dir: &Path) -> Option<PathBuf> {
    let mut rest = vec![];
    let mut existing = git_dir;
    loop {
        match dunce::canonicalize(existing) {
            Ok(mut real) => {
                real.extend(rest.iter().rev());
                return Some(real);
            }
            Err(_) => {
                rest.push(existing.file_name()?);
                existing = existing.parent()?;
            }
        }
    }
}

/// The remotes of `configs`, each read as one spelling of the Git directory, the preferred
/// first. A remote is the first config's that gives it a `url` or `pushurl`, whole, with that
/// config's `insteadOf` rules.
fn from_configs(configs: &[File]) -> JoinRemotes {
    let mut urls = BTreeMap::<String, (Vec<String>, Vec<String>, &File)>::new();
    for config in configs {
        let mut found = BTreeMap::<String, (Vec<String>, Vec<String>, &File)>::new();
        for section in config.sections_by_name("remote").into_iter().flatten() {
            let Some(name) = section.header().subsection_name() else {
                continue;
            };
            let entry = found
                .entry(String::from_utf8_lossy(name).into_owned())
                .or_insert_with(|| (vec![], vec![], config));
            entry.0.extend(
                section
                    .values("url")
                    .into_iter()
                    .map(|url| String::from_utf8_lossy(&url).into_owned()),
            );
            entry.1.extend(
                section
                    .values("pushurl")
                    .into_iter()
                    .map(|url| String::from_utf8_lossy(&url).into_owned()),
            );
        }
        for (name, remote) in found {
            // One that names no destination, as a lone `prune = true`, binds nothing, so it
            // doesn't keep another config's from being read.
            let given = |remote: &(Vec<String>, Vec<String>, &File)| {
                !remote.0.is_empty() || !remote.1.is_empty()
            };
            if urls.get(&name).is_none_or(|have| !given(have)) {
                urls.insert(name, remote);
            }
        }
    }
    let remotes = urls
        .into_iter()
        .map(|(name, (urls, pushes, config))| {
            let fetch = urls.first();
            let expanded = fetch.and_then(|url| rewrite(config, url, "insteadOf"));
            let explicit_push = !pushes.is_empty();
            let pushes = if explicit_push { pushes } else { urls.clone() };
            let push_urls = pushes
                .into_iter()
                .map(|url| {
                    // Explicit pushurl uses insteadOf; fallback URL uses pushInsteadOf first.
                    let rewritten = (!explicit_push)
                        .then(|| rewrite(config, &url, "pushInsteadOf"))
                        .flatten()
                        .or_else(|| rewrite(config, &url, "insteadOf"))
                        .unwrap_or(url);
                    without_credentials(&rewritten)
                })
                .collect();
            (
                name,
                Remote {
                    url: fetch.map(|url| without_credentials(url)),
                    expanded_url: expanded.map(|url| without_credentials(&url)),
                    push_urls,
                },
            )
        })
        .collect();
    JoinRemotes::from_remotes(&remotes)
}

/// Git rewrites once, using the longest matching prefix; the first wins a tie.
fn rewrite(config: &File, url: &str, key: &str) -> Option<String> {
    let mut best = None::<(usize, String)>;
    for section in config.sections_by_name("url").into_iter().flatten() {
        let Some(base) = section.header().subsection_name() else {
            continue;
        };
        for prefix in section.values(key) {
            let prefix = String::from_utf8_lossy(&prefix);
            if url.starts_with(prefix.as_ref())
                && best.as_ref().is_none_or(|(len, _)| prefix.len() > *len)
            {
                best = Some((
                    prefix.len(),
                    format!("{}{}", String::from_utf8_lossy(base), &url[prefix.len()..]),
                ));
            }
        }
    }
    best.map(|(_, url)| url)
}

#[cfg(test)]
mod tests {
    use std::io::Write as _;

    use super::*;

    fn config(text: &str) -> File {
        let mut bytes = text.as_bytes().to_vec();
        File::from_bytes_owned(&mut bytes, Metadata::from(Source::Api), Default::default()).unwrap()
    }

    /// A Git directory read through another spelling of its path, as a short name is, may be
    /// the one an include's condition names: a remote it gives counts, and where both give
    /// one, the first config's wins, but not one that names no destination.
    #[test]
    fn remotes_come_from_either_spelling_of_the_git_directory() {
        let first = config("[remote \"a\"]\n url = https://example.org/first-a\n");
        let second = config(
            "[remote \"a\"]\n url = https://example.org/second-a\n\
             [remote \"b\"]\n url = https://example.org/second-b\n",
        );
        let expected = |text: &str| from_configs(&[config(text)]).bindings;
        assert_eq!(
            from_configs(&[first.clone(), second.clone()]).bindings,
            expected(
                "[remote \"a\"]\n url = https://example.org/first-a\n\
                 [remote \"b\"]\n url = https://example.org/second-b\n"
            )
        );
        assert_ne!(
            from_configs(&[first.clone(), second.clone()]).bindings,
            from_configs(&[first]).bindings
        );
        // A setting of a remote another config gives a destination to doesn't hide it.
        let setting = config("[remote \"a\"]\n prune = true\n");
        assert_eq!(
            from_configs(&[setting.clone(), second.clone()]).bindings,
            from_configs(std::slice::from_ref(&second)).bindings
        );
        assert_eq!(
            from_configs(&[second.clone(), setting]).bindings,
            from_configs(&[second]).bindings
        );
    }

    /// The part of a Git directory's path that exists is resolved, and the rest kept as
    /// written, so that the directory of a clone not yet made has a spelling git will see.
    #[cfg(unix)]
    #[test]
    fn a_path_is_resolved_as_far_as_it_exists() {
        let dir = musubi_testutil::tempdir();
        let real = dunce::canonicalize(dir.path()).unwrap().join("real");
        std::fs::create_dir(&real).unwrap();
        let link = dir.path().join("link");
        std::os::unix::fs::symlink(&real, &link).unwrap();
        assert_eq!(
            resolved(&link.join("later/clone/.git")),
            Some(real.join("later/clone/.git"))
        );
        assert_eq!(
            resolved(&link.join("../real/x/.git")),
            Some(real.join("x/.git"))
        );
    }

    /// Preview expansion agrees with Git, including longest-prefix and tie rules,
    /// multiple push URLs, pushInsteadOf fallbacks, explicit pushes, and credentials.
    #[test]
    fn inherited_destinations_match_git() {
        let env = musubi_testutil::TestEnv::new();
        let repo = env.init_repo("preview");
        let text = r#"
[url "https://example.com/"]
    insteadOf = short:
[url "https://wrong.example/"]
    insteadOf = short:
[url "ssh://git@long.example/"]
    insteadOf = short:long/
[url "ssh://git@push.example/"]
    pushInsteadOf = short:
[remote "inherited.name"]
    url = short:long/repo
    url = short:other
[remote "explicit"]
    url = short:repo
    pushurl = short:push1
    pushurl = short:push2
[remote "credentials"]
    url = https://user:secret@example.org/repo.git
[remote "push-only"]
    pushurl = short:mirror
"#;
        let mut bytes = text.as_bytes().to_vec();
        let config =
            File::from_bytes_owned(&mut bytes, Metadata::from(Source::Api), Default::default())
                .unwrap();
        let expected = from_configs(&[config]);
        let mut file = std::fs::OpenOptions::new()
            .append(true)
            .open(repo.path().join(".git/config"))
            .unwrap();
        file.write_all(text.as_bytes()).unwrap();
        drop(file);
        let node = crate::node::NodeRepo::open(&repo.repo_path(), &repo.settings()).unwrap();
        assert_eq!(
            node.join_summary().unwrap().remote_snapshot().bindings,
            expected.bindings
        );
        assert!(expected.urls.iter().all(|url| !url.contains("secret")));
    }
}
