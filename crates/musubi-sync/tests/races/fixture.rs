//! A hive of real repositories with an in-process hub.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::sync::Arc;

use futures::TryStreamExt as _;
use futures::executor::block_on;
use jj_lib::backend::CommitId;
use jj_lib::config::ConfigLayer;
use jj_lib::config::ConfigSource;
use jj_lib::default_backend_factories::default_backend_factories;
use jj_lib::object_id::ObjectId as _;
use jj_lib::repo::ReadonlyRepo;
use jj_lib::repo::Repo as _;
use jj_lib::revset::RevsetExpression;
use musubi_jj::node::NodeRepo;
use musubi_jj::op_id::CanonicalOp;
use musubi_sync::node::NodeAdapter;
use musubi_testutil::TestRepo;

pub use crate::hive_fixture::Fixture;
use crate::hive_fixture::TestClock;

impl Fixture {
    /// One colocated repository per name, each with its workspace named after it, all
    /// joined to a fresh hive and synced. Dozens of tests start from the same hive, so it is
    /// made once per build of the test binary for each set of names
    /// (`musubi_testutil::recorded`), and each test gets a copy, with nodes that know
    /// nothing of the hub yet, as after a restart.
    pub fn new(names: &[&str]) -> Self {
        Self::recorded(names, "", |_| {})
    }

    /// As `new`, with `setup` run on the hive once it is synced, before it is recorded under
    /// `key`, a name of its own for the setup.
    pub fn recorded(names: &[&str], key: &str, setup: impl FnOnce(&mut Self)) -> Self {
        let mut name = format!("fixture-{}", names.join("-"));
        if !key.is_empty() {
            name = format!("{name}-{key}");
        }
        Self::from_recording(names, &name, setup)
    }

    pub fn sync(&mut self) {
        self.try_sync().unwrap();
    }

    pub fn try_sync(&mut self) -> anyhow::Result<()> {
        self.hive.sync_all()
    }

    pub fn repo(&self, index: usize) -> &TestRepo {
        &self.repos[index]
    }

    /// Writes a file and commits it with `message` as the description.
    pub fn commit(&self, index: usize, file: &str, message: &str) {
        let repo = self.repo(index);
        repo.write_file(file, message);
        repo.jj(&["commit", "-m", message]);
    }

    /// The commit id of the single visible commit whose first description line is
    /// `message`.
    pub fn commit_id(&self, index: usize, message: &str) -> String {
        let ids: Vec<String> = self
            .visible(index)
            .into_iter()
            .filter_map(|line| {
                let mut fields = line.splitn(3, ' ');
                let (id, _change, subject) = (fields.next()?, fields.next()?, fields.next()?);
                (subject == message).then(|| id.to_owned())
            })
            .collect();
        assert_eq!(
            ids.len(),
            1,
            "expected one commit described {message:?}, got {ids:?}"
        );
        ids[0].clone()
    }

    /// Every bookmark with its targets, from `jj bookmark list --all-remotes`.
    pub fn bookmarks(&self, index: usize) -> BTreeMap<String, String> {
        // A tracked remote bookmark with no local bookmark lists as a deleted local
        // bookmark; skip those.
        let template = r#"if(present, name ++ "@" ++ remote ++ "\t" ++ if(conflict, "conflict:" ++ added_targets.map(|c| c.commit_id()).join(","), normal_target.commit_id()) ++ "\n")"#;
        self.repo(index)
            .jj(&["bookmark", "list", "--all-remotes", "-T", template])
            .lines()
            .filter_map(|line| line.split_once('\t'))
            .map(|(name, target)| (name.to_owned(), target.to_owned()))
            .collect()
    }

    /// The workspaces this machine's view has, with their working-copy commits: its own,
    /// and the other machines' as `<machine>/<workspace>`.
    pub fn workspaces(&self, index: usize) -> BTreeMap<String, String> {
        let template = r#"name ++ "\t" ++ target.commit_id() ++ "\n""#;
        self.repo(index)
            .jj(&["workspace", "list", "-T", template])
            .lines()
            .filter_map(|line| line.split_once('\t'))
            .map(|(name, target)| (name.to_owned(), target.to_owned()))
            .collect()
    }

    /// Visible commits with their change ids and descriptions.
    pub fn visible(&self, index: usize) -> BTreeSet<String> {
        let template =
            r#"commit_id ++ " " ++ change_id ++ " " ++ description.first_line() ++ "\n""#;
        self.repo(index)
            .jj(&["log", "--no-graph", "-r", "all()", "-T", template])
            .lines()
            .map(str::to_owned)
            .collect()
    }

    /// Machine `index`'s identity in the hive, the key its workspaces are under.
    pub fn machine_key(&self, index: usize) -> String {
        self.hive.members[index]
            .adapter
            .repo()
            .machine()
            .key()
            .to_owned()
    }

    /// The node of machine `index`, to act on as musubi's commands do, with its time moved
    /// on to now.
    pub fn node(&mut self, index: usize) -> &mut NodeRepo {
        self.hive.members[index].adapter.repo_mut()
    }

    /// Sets `musubi.machine-name` on machine `index`, as `jj config set --user` there would
    /// for its daemon, which reads it at its next sync. Restarting the daemon (`reopen`)
    /// unsets it again.
    pub fn set_machine_name(&mut self, index: usize, name: &str) {
        self.set_user_config(index, &format!("musubi.machine-name = {name:?}"));
    }

    /// Sets user-level config `text` on machine `index`'s daemon, as `set_machine_name` does.
    pub fn set_user_config(&mut self, index: usize, text: &str) {
        let node = self.node(index);
        let mut config = node.loader().settings().config().clone();
        config.add_layer(ConfigLayer::parse(ConfigSource::User, text).unwrap());
        let settings = node.loader().settings().with_new_config(config).unwrap();
        node.set_settings(settings);
    }

    /// The machines the hub names at its head, by key, with their names there, as `musubi
    /// list` lists them.
    pub fn hub_names(&self) -> BTreeMap<String, String> {
        let index = musubi_hub::index::HiveIndex::rebuild(self.hive.hub.store()).unwrap();
        let named = index.machines;
        musubi_jj::workspaces::display_names(&named, |_| false)
    }

    /// Restarts machine `index`'s daemon, as after a crash: it opens the repository again,
    /// keeping nothing it held in memory, and its protocol state starts again.
    pub fn reopen(&mut self, index: usize) {
        // A crash doesn't record what it was writing, as dropping the node would.
        self.node(index).crash_before_settling();
        let repo = &self.repos[index];
        let node = NodeRepo::open(&repo.repo_path(), &repo.settings())
            .unwrap()
            .with_repo_config(Some(repo.repo_config_path()));
        let mut adapter = NodeAdapter::new(node).unwrap();
        adapter.set_clock(Box::new(TestClock(self.env.clock())));
        self.hive.members[index].adapter = adapter;
        self.hive.restart(index);
    }

    /// The names of the workspaces in machine `index`'s view, read in process, so that
    /// reading them snapshots nothing: a snapshot is work, which would bring a machine the
    /// hive has forgotten back.
    pub fn workspace_names(&self, index: usize) -> BTreeSet<String> {
        self.load(index)
            .view()
            .wc_commit_ids()
            .keys()
            .map(|name| name.as_str().to_owned())
            .collect()
    }

    /// The machines whose workspaces the hub's head has: those present, with workspaces.
    pub fn shown_machines(&self) -> BTreeSet<String> {
        self.hub_workspaces()
            .iter()
            .filter_map(|key| key.split_once('/'))
            .map(|(machine, _)| machine.to_owned())
            .collect()
    }

    /// The workspaces the hub's head has, by key: `<machine key>/<workspace>`.
    pub fn hub_workspaces(&self) -> BTreeSet<String> {
        let store = self.hive.hub.store();
        let head = CanonicalOp(store.head().1.clone());
        if head == *store.canonical().root_operation_id() {
            return BTreeSet::new();
        }
        store
            .canonical()
            .read_operation_view(&head)
            .unwrap()
            .wc_commit_ids
            .into_keys()
            .map(|key| key.as_str().to_owned())
            .collect()
    }

    /// The repository at its head, read in process: unlike a `jj` command, reading it
    /// snapshots nothing and imports nothing from git.
    pub fn load(&self, index: usize) -> Arc<ReadonlyRepo> {
        let repo = self.repo(index);
        let loader = default_backend_factories()
            .load_repo(&repo.settings(), &repo.repo_path())
            .unwrap();
        block_on(loader.load_at_head(None)).unwrap()
    }

    /// The hive's invariants once synced: running `jj` everywhere and syncing again
    /// reaches a fixed point within a few rounds (each machine's next command may reset its
    /// own git HEAD after a rebase, which replicates once, but nothing ping-pongs); then
    /// every machine agrees on visible commits and bookmarks, each machine shows the
    /// working copies of the other machines the hive hasn't forgotten, where they are, each
    /// colocated repository's git branches match its bookmarks that are not conflicted or on
    /// the root commit, and `jj status` changes nothing.
    pub fn assert_converged(&mut self) {
        let mut settled = false;
        for _ in 0..3 {
            let head = self.hive.hub_head();
            for index in 0..self.repos.len() {
                self.repo(index).jj(&["status"]);
            }
            self.sync();
            if self.hive.hub_head() == head {
                settled = true;
                break;
            }
        }
        assert!(
            settled,
            "the hive keeps changing: running jj and syncing never settles"
        );
        // Read in process, which spares a few hundred `jj` commands over the catalogue:
        // every machine has run `jj status` since the hive last changed, so a command would
        // snapshot and import nothing first.
        let repos: Vec<Arc<ReadonlyRepo>> = (0..self.repos.len()).map(|i| self.load(i)).collect();
        let workspaces: Vec<BTreeMap<String, String>> = repos
            .iter()
            .map(|repo| {
                repo.view()
                    .wc_commit_ids()
                    .iter()
                    .map(|(name, id)| (name.as_str().to_owned(), id.hex()))
                    .collect()
            })
            .collect();
        let shown_machines = self.shown_machines();
        let keys: Vec<String> = (0..self.repos.len()).map(|i| self.machine_key(i)).collect();
        // A machine's own workspaces are those named without a `/`: it doesn't sync while it
        // has another.
        for (index, shown) in workspaces.iter().enumerate() {
            let mut shown: Vec<String> = shown
                .iter()
                .filter(|(name, _)| name.contains('/'))
                .map(|(_, commit)| commit.clone())
                .collect();
            let mut actual: Vec<String> = (0..self.repos.len())
                .filter(|&other| other != index && shown_machines.contains(&keys[other]))
                .flat_map(|other| {
                    workspaces[other]
                        .iter()
                        .filter(move |(name, _)| !name.contains('/'))
                        .map(|(_, commit)| commit.clone())
                })
                .collect();
            shown.sort();
            actual.sort();
            assert_eq!(shown, actual, "other machines' working copies on {index}");
        }
        let visible: Vec<BTreeSet<String>> = repos.iter().map(visible).collect();
        let bookmarks: Vec<BTreeMap<String, String>> = repos.iter().map(local_bookmarks).collect();
        for index in 0..self.repos.len() {
            assert_eq!(
                visible[index], visible[0],
                "visible commits differ on {index}"
            );
            assert_eq!(
                bookmarks[index], bookmarks[0],
                "bookmarks differ on {index}"
            );
            self.assert_git_matches(index, &bookmarks[index]);
            self.repo(index).jj(&["status"]);
            assert_eq!(
                self.load(index).op_id(),
                repos[index].op_id(),
                "`jj status` on {index} created an operation"
            );
        }
    }

    fn assert_git_matches(&self, index: usize, bookmarks: &BTreeMap<String, String>) {
        // A repository that isn't colocated keeps its git store inside `.jj`, with no
        // `.git` to check.
        if self.repo(index).repo_path().join("store/git").is_dir() {
            return;
        }
        let refs = self.repo(index).git(&[
            "for-each-ref",
            "--format=%(refname:short) %(objectname)",
            "refs/heads",
        ]);
        let git: BTreeMap<String, String> = refs
            .lines()
            .filter_map(|line| line.split_once(' '))
            .map(|(name, id)| (name.to_owned(), id.to_owned()))
            .collect();
        for (local, target) in bookmarks {
            // git has no root commit, so jj leaves a branch where it was when its bookmark
            // moves there, as when concurrent operations abandon the commit under it.
            let root = !target.is_empty() && target.bytes().all(|b| b == b'0');
            if target.starts_with("conflict:") || root {
                continue;
            }
            assert_eq!(
                git.get(local),
                Some(target),
                "git branch {local} on {index}"
            );
        }
    }
}

/// Visible commits with their change ids and descriptions' first lines.
fn visible(repo: &Arc<ReadonlyRepo>) -> BTreeSet<String> {
    let revset = RevsetExpression::visible_heads()
        .ancestors()
        .evaluate(repo.as_ref())
        .unwrap();
    let ids: Vec<CommitId> = block_on(revset.stream().try_collect()).unwrap();
    ids.iter()
        .map(|id| {
            let commit = repo.store().get_commit(id).unwrap();
            let subject = commit.description().lines().next().unwrap_or_default();
            format!("{} {} {subject}", id.hex(), commit.change_id().hex())
        })
        .collect()
}

/// Local bookmarks with their targets: a commit id, or `conflict:` and the ids it adds.
fn local_bookmarks(repo: &Arc<ReadonlyRepo>) -> BTreeMap<String, String> {
    repo.view()
        .local_bookmarks()
        .map(|(name, target)| {
            let target = match target.as_normal() {
                Some(id) => id.hex(),
                None => {
                    let added: Vec<String> = target.adds().flatten().map(|id| id.hex()).collect();
                    format!("conflict:{}", added.join(","))
                }
            };
            (name.as_str().to_owned(), target)
        })
        .collect()
}
