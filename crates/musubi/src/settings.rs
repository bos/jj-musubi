//! jj settings, loaded exactly as the `jj` CLI loads them.
//!
//! musubi writes operations and, when merging, commits on the user's behalf, so it must use
//! the same identity, hostname, and signing configuration as `jj` itself, including the
//! repo's config and conditional scopes. Its own settings live in jj's config too, under
//! `musubi.` (see [`crate::config::Settings`]).

use std::path::Path;
use std::path::PathBuf;

use anyhow::Context as _;
use jj_cli::config::ConfigEnv;
use jj_cli::config::RawConfig;
use jj_cli::config::config_from_environment;
use jj_cli::config::default_config_layers;
use jj_cli::ui::Ui;
use jj_lib::config::ConfigLayer;
use jj_lib::config::StackedConfig;
use jj_lib::git_backend::GitBackend;
use jj_lib::settings::UserSettings;
use jj_lib::simple_backend::SimpleBackend;
use jj_lib::store_factories::read_store_type;
use musubi_jj::objects::Backend;

/// Read the commit backend where jj's default workspace loader reads it.
fn commit_backend(repo_path: &Path) -> Option<String> {
    read_store_type("commit", repo_path.join("store").join("type")).ok()
}

/// jj's config outside any repository: its defaults, the system's and the user's config, and
/// what the environment sets.
fn base() -> anyhow::Result<(ConfigEnv, RawConfig)> {
    let env = ConfigEnv::from_environment();
    let mut raw = config_from_environment(default_config_layers());
    env.reload_system_config(&mut raw)
        .context("loading system config")?;
    env.reload_user_config(&mut raw)
        .context("loading user config")?;
    Ok((env, raw))
}

/// jj's config as `jj` sees it outside any repository, where musubi reads the settings that
/// are a machine's rather than a repository's.
pub fn user_config() -> anyhow::Result<StackedConfig> {
    let (env, raw) = base()?;
    env.resolve_config(&raw).context("resolving config")
}

/// Sets `name` to `value` in the user's jj config, as `jj config set --user` does: in the
/// first file jj reads it from, or a new one where it reads none.
pub fn set_user_config(name: &str, value: &str) -> anyhow::Result<()> {
    let (env, raw) = base()?;
    let name: jj_lib::config::ConfigNamePathBuf = name.parse()?;
    let mut file = env
        .user_config_files(&raw)
        .map_err(|err| anyhow::anyhow!("finding the user config: {err:?}"))?
        .into_iter()
        .next()
        .context("jj has no user config file here")?;
    file.set_value(&name, value)?;
    file.save()?;
    Ok(())
}

/// Loads settings for the repository at `repo_path` (its `.jj/repo` directory), as seen
/// from the workspace at `workspace_root`: the system's and the user's config, the
/// repository's, and the workspace's.
pub fn load(workspace_root: &Path, repo_path: &Path) -> anyhow::Result<UserSettings> {
    load_for(
        repo_path,
        Some(workspace_root),
        commit_backend(repo_path),
        None,
    )
}

/// Loads repo settings before selecting a workspace.
pub(super) fn load_repo(repo_path: &Path) -> anyhow::Result<UserSettings> {
    load_for(repo_path, None, commit_backend(repo_path), None)
}

/// Resolve `--when.commit-backends` before the clone has a store, as jj does for a new
/// workspace. Both Git object formats use the same backend name in jj config.
pub fn load_for_clone(
    workspace_root: &Path,
    backend: Backend,
    overrides: Option<ConfigLayer>,
) -> anyhow::Result<UserSettings> {
    let name = match backend {
        Backend::Git(_) => GitBackend::NAME,
        Backend::Simple => SimpleBackend::NAME,
    };
    load_for(
        &workspace_root.join(".jj/repo"),
        Some(workspace_root),
        Some(name.to_owned()),
        overrides,
    )
}

fn load_for(
    repo_path: &Path,
    workspace_root: Option<&Path>,
    backend: Option<String>,
    overrides: Option<ConfigLayer>,
) -> anyhow::Result<UserSettings> {
    let ui = Ui::null();
    let (mut env, mut raw) = base()?;
    if let Some(layer) = overrides {
        raw.as_mut().add_layer(layer);
    }
    env.reset_repo_path(repo_path, backend);
    env.reload_repo_config(&ui, &mut raw)
        .map_err(|err| anyhow::anyhow!("loading repo config: {err:?}"))?;
    if let Some(workspace_root) = workspace_root {
        env.reset_workspace_path(workspace_root);
        env.reload_workspace_config(&ui, &mut raw)
            .map_err(|err| anyhow::anyhow!("loading workspace config: {err:?}"))?;
    }
    let config = env.resolve_config(&raw).context("resolving config")?;
    UserSettings::from_config_and_home_dir(config, env.home_dir().map(ToOwned::to_owned))
        .context("reading settings")
}

/// Whether two loads resolved the same configuration. Defaults and the environment stay
/// fixed in a daemon; the other layers include conditional scopes and files created since
/// it started. Compare their text as well as their paths, since a file's modification time
/// can stay the same through a fast edit or a restore.
pub fn unchanged(before: &UserSettings, after: &UserSettings) -> bool {
    let layers = |settings: &UserSettings| {
        settings
            .config()
            .layers()
            .iter()
            .filter(|layer| layer.source != jj_lib::config::ConfigSource::Default)
            .map(|layer| (layer.source, layer.path.clone(), layer.data.to_string()))
            .collect::<Vec<_>>()
    };
    layers(before) == layers(after)
}

/// jj's repo config file for the repository at `repo_path`, where jj keeps it, outside the
/// repository. Like `jj config set --repo`, gives the repository a config id if it has none.
pub fn repo_config_path(repo_path: &Path) -> anyhow::Result<Option<PathBuf>> {
    let ui = Ui::null();
    let mut env = ConfigEnv::from_environment();
    env.reset_repo_path(repo_path, commit_backend(repo_path));
    env.repo_config_path(&ui)
        .map_err(|err| anyhow::anyhow!("finding the repo config: {err:?}"))
}

/// [`repo_config_path`], but `None` for a repository without a config id, which only joining
/// gives it.
pub fn existing_repo_config_path(repo_path: &Path) -> anyhow::Result<Option<PathBuf>> {
    if !repo_path.join("config-id").exists() {
        return Ok(None);
    }
    repo_config_path(repo_path)
}

/// Where jj keeps the config of the repository with `config_id`, and the record of where it
/// last saw it, under the user's jj config directory.
pub fn config_id_dir(config_id: &str) -> Option<PathBuf> {
    ConfigEnv::from_environment()
        .repo_configs_root_dir()
        .map(|root| root.join(config_id))
}

/// The `.jj/repo` directory jj last saw the repository with `config_id` at: jj records it
/// for each repository it opens, under the user's jj config directory, and when it finds a
/// repository moved, records where it went.
pub fn path_of_config_id(config_id: &str) -> Option<PathBuf> {
    let dir = config_id_dir(config_id)?;
    let metadata = jj_lib::secure_config::read_metadata(&dir).ok()?;
    Some(
        jj_lib::secure_config::metadata_path(&metadata)
            .ok()??
            .to_owned(),
    )
}
