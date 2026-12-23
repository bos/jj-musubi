# Releasing

A release is a tag on main, a GitHub release with a build for each platform, and the crates
on crates.io, all at one version.

## Write the release notes

Compare `release-notes/unreleased.md` with the changes since the previous release and the
affected user guides. If there is no draft, start one. Follow the
[release note style guide](../../release-notes/AGENTS.md).

Group related changes by what users can do or need to do. Combine commits that solve the
same problem. Leave out internal changes unless you can explain their effect on users.
Keep each entry useful to someone who never opens the linked issue or pull request.

Check commands against the built-in help or try them in a disposable repo. Verify upgrade
advice against the previous release. Distinguish the jj library built into musubi from the
`jj` command a user needs on their machine. Check links and preview the rendered Markdown.

## Prepare the version

1. [Write the release notes](#write-the-release-notes). Check that they cover breaking
   changes, upgrade steps and the dates when compatibility code can go.
2. Review changes since the latest `v*` tag (`jj tag list`) against
   [AGENTS.md, "Compatibility"](../../AGENTS.md#compatibility). Each change to what machines
   and hubs must agree on needs its own `PROTOCOL_VERSION` bump, including changes between
   releases. Find compatibility code with `grep -rn 'Compatibility until' crates`. Where its
   date has passed and an earlier release shipped it, remove it and what the docs say of it,
   and say in the new release notes what stops working.
3. In `Cargo.toml`, set the workspace's `version` and the exact versions its crates require
   of each other to the release version, and run `cargo update --workspace` to put it in
   `Cargo.lock`.
   The version must be above the one the workspace gives now, which every build deployed
   from source since the last release follows, so that machines on those builds take the
   release as newer. Until 1.0, a release that changes `PROTOCOL_VERSION`, or breaks anything
   else, bumps the minor version (0.1.x to 0.2.0), and any other release the patch version.
   Where the guides name the coming release, give them this version.
4. Rename `release-notes/unreleased.md` to `release-notes/v<version>.md` and include it in
   the release commit. Check links to the new tag against the files you are about to tag.
5. Run `just check`, and land the change on main. Until the tag is pushed, don't deploy main
   (`upgrade-from-source --deploy`): a build deployed from it would be newer than the release.

## Tag and build

Push a tag matching the version. These examples use `0.6.0`; substitute the version chosen
above:

```sh
jj tag set v0.6.0 -r main
jj git push --remote origin --tag v0.6.0
```

`.github/workflows/release.yml` checks that the tag matches the workspace's version and
that the matching notes file has content. It then builds `musubi` for Linux (static), macOS and
Windows, each on x86_64 and aarch64, with build provenance attestations. It attaches the
archives and their checksums to a draft GitHub release.

The draft uses `release-notes/<tag>.md` as its body. Review the rendered notes and check
the links against the new tag before publishing.

To build just the archives, run the workflow from the Actions tab and select a branch.
Selecting a release tag also creates a draft.

## Publish the Dev Container Feature

The Feature downloads builds from GitHub releases. It has its own version in
`features/musubi/devcontainer-feature.json`. Bump that version when its files change, then run
**Publish Dev Container Feature** from the Actions tab once the change lands. Wait until
jj-musubi 0.48.0 is public before publishing the Feature for the first time. Then set the
`jj-musubi/musubi` package's visibility to public so other projects can use it.

## Publish the crates

Once the release has built, publish the crates from the tagged commit, with a crates.io
token (`cargo login`). A published version can't be replaced, only yanked:

```sh
jj new v0.6.0
cargo publish --workspace --locked
```
