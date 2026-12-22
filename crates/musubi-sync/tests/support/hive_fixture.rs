//! Records and reopens a hive of real repositories with deterministic node clocks.

#![allow(clippy::unwrap_used)]

use std::path::Path;

use musubi_jj::node::NodeRepo;
use musubi_jj::objects::Backend;
use musubi_sync::hive::Hive;
use musubi_sync::node::Clock;
use musubi_testutil::TestEnv;
use musubi_testutil::TestRepo;

/// The environment's clock, for its nodes: their operations take their times from it, as
/// the `jj` commands' do, and they judge copies unused by it.
pub struct TestClock(pub musubi_testutil::Clock);

impl Clock for TestClock {
    fn now(&self) -> std::time::SystemTime {
        self.0.now()
    }

    fn tick(&self, repo: &mut NodeRepo) {
        repo.set_settings(self.0.retime(repo.loader().settings()));
    }
}

/// Adds `node` to `hive`, keeping `env`'s time.
pub fn add_node(hive: &mut Hive, env: &TestEnv, node: NodeRepo) {
    let index = hive.add(node).unwrap();
    hive.members[index]
        .adapter
        .set_clock(Box::new(TestClock(env.clock())));
}

pub struct Fixture {
    pub env: TestEnv,
    pub repos: Vec<TestRepo>,
    pub hive: Hive,
}

impl Fixture {
    /// Records one colocated repository per name, joined and synced before `setup` runs.
    /// Each caller gets a copy whose nodes start with fresh sync state, as after a restart.
    pub fn from_recording(names: &[&str], key: &str, setup: impl FnOnce(&mut Self)) -> Self {
        let base = Path::new(env!("CARGO_TARGET_TMPDIR"));
        let saved = musubi_testutil::recorded(base, key, |dir| {
            let env = TestEnv::new();
            let repos = names.iter().map(|name| env.init_repo(name)).collect();
            let mut fixture = Self::join(env, repos);
            setup(&mut fixture);
            let Self { env, repos, hive } = fixture;
            // Its nodes finish writing what they realized as they close.
            drop(hive);
            // Where jj keeps each repository's config, which a copy keeps in the same place
            // in its own environment: asking jj for each test's copy would start it again.
            let configs: Vec<String> = repos
                .iter()
                .map(|repo| {
                    let path = repo.repo_config_path();
                    let path = path
                        .strip_prefix(env.root())
                        .expect("jj keeps repo config in the environment's home");
                    path.to_str().unwrap().to_owned()
                })
                .collect();
            env.save(dir);
            std::fs::write(dir.join("configs"), configs.join("\n")).unwrap();
            // Gone even where MUSUBI_KEEP_TEST_DIRS keeps the rest: jj takes a repository
            // whose recorded path is still there for a copy, and gives a copy a config of its
            // own.
            std::fs::remove_dir_all(env.root()).unwrap();
        });
        let env = TestEnv::restore(&saved);
        let repos: Vec<TestRepo> = names.iter().map(|name| env.repo_handle(name)).collect();
        let configs = std::fs::read_to_string(saved.join("configs")).unwrap();
        let mut hive = Hive::open(&env.root().join("hub")).unwrap();
        for (repo, config) in repos.iter().zip(configs.lines()) {
            let node = NodeRepo::open(&repo.repo_path(), &repo.settings())
                .unwrap()
                .with_repo_config(Some(env.root().join(config)));
            add_node(&mut hive, &env, node);
        }
        Self { env, repos, hive }
    }

    /// Joins already-created repositories to a fresh hive and syncs.
    pub fn join(env: TestEnv, repos: Vec<TestRepo>) -> Self {
        let mut fixture = Self::unsynced(env, repos);
        fixture.hive.sync_all().unwrap();
        fixture
    }

    /// Joins repositories without syncing.
    pub fn unsynced(env: TestEnv, repos: Vec<TestRepo>) -> Self {
        let hive = Hive::new(&env.root().join("hub"), Backend::GIT).unwrap();
        let mut fixture = Self {
            env,
            repos: Vec::with_capacity(repos.len()),
            hive,
        };
        for repo in repos {
            fixture.add(repo);
        }
        fixture
    }

    /// Joins another repository to the hive, without syncing.
    pub fn add(&mut self, repo: TestRepo) {
        let mut node = NodeRepo::open(&repo.repo_path(), &repo.settings())
            .unwrap()
            .with_repo_config(Some(repo.repo_config_path()));
        node.create_join_operation(&format!("musubi: {} joins", repo.machine()))
            .unwrap();
        add_node(&mut self.hive, &self.env, node);
        self.repos.push(repo);
    }
}
