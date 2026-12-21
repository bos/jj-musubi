//! Gathering and printing this machine's hubs, hives, and copies.

mod template;

use std::collections::BTreeMap;
use std::collections::HashMap;
use std::io::Write as _;
use std::path::Path;
use std::time::Duration;

use jj_cli::formatter::FormatterExt as _;
use musubi_hub::hub_dir::HiveId;
use musubi_hub::hub_dir::HiveSummary;
use musubi_sync::wire::HubWideReply;
use musubi_sync::wire::HubWideRequest;

use self::template::Line;
use self::template::Lister;
use crate::block_on;
use crate::config::Entry;
use crate::config::HiveConfig;
use crate::config::UserState;
use crate::copy;
use crate::daemon;
use crate::daemon::Status;
use crate::hub;
use crate::login;
use crate::repo::Located;
use crate::repo::follow_move;
use crate::socket::Socket;
use crate::ui::Ui;

/// A repository on this machine that is part of a hive.
struct Copy {
    /// Its machine key.
    key: String,
    located: Located,
    hive: HiveConfig,
    status: Option<Status>,
}

/// Lists what it can: a daemon or hub out of reach is a line of the listing. `cwd`, the
/// current directory, if it still exists, is where a template shows paths from.
pub fn list(
    ui: &Ui,
    cwd: Option<&Path>,
    template: Option<&str>,
    socket: anyhow::Result<Socket>,
) -> anyhow::Result<()> {
    let lister = Lister::new(ui, template, cwd.unwrap_or_else(|| Path::new("/")))?;
    let state = UserState::load()?;
    let (daemon, statuses) = block_on(async {
        let running = match &socket {
            Ok(socket) => daemon::running(socket).await,
            Err(err) => Err(anyhow::anyhow!("{err:#}")),
        };
        let client = match running {
            Ok(Some(client)) => client,
            Ok(None) => {
                let running = match socket.as_ref().ok().and_then(daemon::unreachable) {
                    Some(problem) => Err(anyhow::anyhow!(problem)),
                    None => Ok(false),
                };
                return Ok((running, BTreeMap::new()));
            }
            Err(err) => return Ok((Err(err), BTreeMap::new())),
        };
        let statuses: BTreeMap<String, Status> = client
            .status(Duration::from_secs(10))
            .await?
            .into_iter()
            .map(|repo| (repo.key, repo.status))
            .collect();
        Ok::<_, anyhow::Error>((Ok(true), statuses))
    })?;
    // A copy moved here is served here from now on.
    if let Some(cwd) = cwd
        && let Ok(located) = Located::find(cwd)
        // jj, looking at it, could write to another user's repository.
        && copy::check_owner(&located.repo_path).is_ok()
        && let Ok(found) = copy::Found::resolve(&located)
        && let Some(entry) = found.key.as_deref().and_then(|key| state.entry(key))
        && copy::standing_of(&located, &found, Some(entry)) == copy::Standing::Copy
        && let Ok(socket) = &socket
        && let Err(err) = follow_move(ui, &located, entry, socket)
    {
        writeln!(
            ui.warning(),
            "Couldn't sync this repository from here: {err:#}"
        )?;
    }
    let state = UserState::load()?;
    let mut copies = vec![];
    let mut missing = vec![];
    let mut unlisted = HashMap::<String, Vec<&Entry>>::new();
    for entry in &state.copies {
        // Where jj last saw it, if it moved and no daemon has followed it yet.
        let Ok(copy::Resolved { located, hive, .. }) = copy::resolve(entry) else {
            unlisted
                .entry(entry.hive.to_string())
                .or_default()
                .push(entry);
            missing.push(entry);
            continue;
        };
        let status = statuses
            .get(&entry.key)
            .cloned()
            .or_else(|| Status::load(&located.repo_path));
        copies.push(Copy {
            key: entry.key.clone(),
            located,
            hive,
            status,
        });
    }
    let hubs = UserState::known_hubs(state.default_hub()?, copies.iter().map(|copy| &copy.hive));
    if hubs.is_empty() && template.is_none() {
        no_hubs(ui)?;
    }
    let mut by_hub = HashMap::<_, Vec<_>>::new();
    for copy in &copies {
        by_hub
            .entry(&copy.hive.hub)
            .or_default()
            .push((HiveId::from(copy.hive.hive), copy));
    }
    for hub in &hubs {
        let here = by_hub.remove(hub).unwrap_or_default();
        let mut by_hive = HashMap::<_, Vec<_>>::new();
        for (id, copy) in &here {
            by_hive.entry(id).or_default().push(*copy);
        }
        let listing = block_on(list_hub(hub));
        let reached = listing.is_ok();
        let problem = listing.as_ref().err().map(|err| format!("{err:#}"));
        lister.print(&Line::hub(hub, problem))?;
        for info in listing.unwrap_or_default() {
            let hive = Line::hive(hub, &info);
            lister.print(&hive)?;
            for copy in by_hive.remove(&info.id).unwrap_or_default() {
                // Remember renames for the next time the hub is out of reach.
                copy.hive.note_name(&copy.located.repo_path, &info.name);
                lister.print(&copy_line(&hive, copy))?;
            }
            print_missing(&lister, &hive, &mut unlisted)?;
        }
        // Keep entry order for copies absent from the listing, including an offline hub.
        for (id, copy) in &here {
            if by_hive.contains_key(id) {
                let mut hive = hive_here(hub, reached, copy);
                if reached {
                    hive.problem = "no longer on the hub".to_owned();
                }
                lister.print(&hive)?;
                lister.print(&copy_line(&hive, copy))?;
                print_missing(&lister, &hive, &mut unlisted)?;
            }
        }
    }
    // Copies not where their entries say, of hives no hub listed: with their hives' ids
    // alone, which their entries keep.
    for entry in &missing {
        if !unlisted.contains_key(&entry.hive.to_string()) {
            continue;
        }
        let hive = Line {
            id: entry.hive.to_string(),
            ..Line::default()
        };
        lister.print(&missing_line(&hive, entry))?;
    }
    // As jj's list commands print only their lines when given a template.
    if template.is_some() {
        return Ok(());
    }
    if let Some(entry) = missing.first() {
        writeln!(
            ui.hint(),
            "A copy not where it was syncs again if it comes back, or once jj runs in it where it \
             was moved to. If it's gone, `musubi leave {}` stops looking for it.",
            crate::ui::shell_word(&entry.path.display().to_string())
        )?;
    }
    let mut out = ui.stdout();
    let at_login = if login::installed(login::Service::Daemon) {
        format!("starts {}", login::STARTS)
    } else {
        format!(
            "doesn't start {}; `musubi daemon install` makes it",
            login::STARTS
        )
    };
    write!(out, "Daemon: ")?;
    match daemon {
        Ok(true) => writeln!(
            out,
            "running, serving {}; {at_login}",
            repositories(statuses.len())
        )?,
        Ok(false) => {
            write!(out.labeled("problem"), "not running")?;
            writeln!(out, " ({at_login}); `musubi daemon start` starts it")?;
        }
        Err(err) => writeln!(out.labeled("problem"), "{err:#}")?,
    }
    Ok(())
}

/// Says that this machine knows no hub, and what to do.
pub fn no_hubs(ui: &Ui) -> std::io::Result<()> {
    writeln!(ui.stdout(), "No hubs yet.")?;
    writeln!(
        ui.hint(),
        "Run `musubi hub` on one machine, then the join command it prints."
    )
}

/// Show each missing copy under the first occurrence of its hive.
fn print_missing(
    lister: &Lister,
    hive: &Line,
    unlisted: &mut HashMap<String, Vec<&Entry>>,
) -> anyhow::Result<()> {
    for entry in unlisted.remove(&hive.id).unwrap_or_default() {
        lister.print(&missing_line(hive, entry))?;
    }
    Ok(())
}

/// The line of a copy that isn't where `entry` says, of the hive on line `hive`.
fn missing_line(hive: &Line, entry: &Entry) -> Line {
    let why = why_missing(entry);
    Line {
        path: Some(entry.path.clone()),
        machine: listed_as(hive, &entry.key),
        status: format!("not syncing: {why}"),
        problem: why,
        ..hive.clone()
    }
}

/// Why `entry`'s path doesn't hold the copy it names.
fn why_missing(entry: &Entry) -> String {
    match copy::at_path(entry, &entry.path) {
        Ok(_) => "it is back".to_owned(),
        Err(copy::Unavailable::Missing) => "it's missing".to_owned(),
        Err(copy::Unavailable::Mismatch(why)) => {
            format!("the repository there isn't the copy: {why}")
        }
        Err(copy::Unavailable::Read(err)) => format!("{err:#}"),
    }
}

/// The name the hub lists the copy whose machine key is `key` under, where that isn't its
/// machine's name, as while another machine in the hive has the same name; else empty, as when
/// the hub doesn't list the copy.
fn listed_as(hive: &Line, key: &str) -> String {
    hive.qualified.get(key).cloned().unwrap_or_default()
}

/// The machines in a hive, as shell completion shows them.
pub fn machines(info: &HiveSummary) -> String {
    match info.machines.as_slice() {
        [] => "no machines yet".to_owned(),
        [one] => format!("1 machine: {one}"),
        all => format!("{} machines: {}", all.len(), all.join(", ")),
    }
}

/// The line of `copy`'s hive, on `hub`, as this machine knows it: by name and id.
fn hive_here(hub: &str, reached: bool, copy: &Copy) -> Line {
    Line {
        hub: hub.to_owned(),
        reached,
        hive: copy.hive.display_name(),
        id: copy.hive.hive.to_string(),
        ..Line::default()
    }
}

/// The line of `copy`, of the hive on line `hive`.
fn copy_line(hive: &Line, copy: &Copy) -> Line {
    let status = copy.status.as_ref();
    Line {
        path: Some(copy.located.workspace_root.clone()),
        machine: listed_as(hive, &copy.key),
        status: describe(status),
        problem: status
            .and_then(|status| status.error.clone())
            .unwrap_or_default(),
        ..hive.clone()
    }
}

pub async fn list_hub(hub: &str) -> anyhow::Result<Vec<HiveSummary>> {
    // Over ssh, through a ProxyCommand, connecting takes a while.
    let limit = Duration::from_secs(if hub::is_local(hub) { 3 } else { 15 });
    let connection = hub::connect(hub, limit).await?;
    list_over(&connection, hub).await
}

/// Read the pages over one connection, then order the complete listing by name.
pub(crate) async fn list_over(
    connection: &hub::Connection,
    hub: &str,
) -> anyhow::Result<Vec<HiveSummary>> {
    let mut all = Vec::<HiveSummary>::new();
    loop {
        let after = all.last().map(|hive| hive.id.clone());
        let reply = hub::ask_over(connection, hub, HubWideRequest::List { after }).await?;
        let HubWideReply::Hives { hives, more } = reply else {
            anyhow::bail!("unexpected reply from the hub: {reply:?}");
        };
        anyhow::ensure!(
            !more || !hives.is_empty(),
            "the hub sent an empty page with more to come"
        );
        for hive in hives {
            anyhow::ensure!(
                all.last().is_none_or(|last| last.id < hive.id),
                "the hub sent hives out of order"
            );
            all.push(hive);
        }
        if !more {
            all.sort_by(|a, b| a.name.cmp(&b.name));
            return Ok(all);
        }
    }
}

/// How syncing goes, as `status` says.
fn describe(status: Option<&Status>) -> String {
    let Some(status) = status else {
        return "not synced yet".to_owned();
    };
    if let Some(error) = &status.error {
        return format!("sync failing: {error}");
    }
    match status.last_success {
        Some(t) => format!("synced {}s ago", daemon::now().saturating_sub(t)),
        None => "not synced yet".to_owned(),
    }
}

/// `n` repositories, in words.
fn repositories(n: usize) -> String {
    if n == 1 {
        "1 repository".to_owned()
    } else {
        format!("{n} repositories")
    }
}
