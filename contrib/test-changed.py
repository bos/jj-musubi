#!/usr/bin/env python3
"""Run nextest for the workspace crates affected by a jj diff."""

import argparse
import json
from pathlib import Path, PurePosixPath
import shlex
import subprocess
import sys


def affected_args(paths):
    paths = {
        path for path in paths
        if not (path.suffix == ".md" and (len(path.parts) == 1 or path.parts[0] == "docs"))
    }
    if not paths:
        return None
    if any(path.parts[0] != "crates" for path in paths):
        return ["--workspace"]

    metadata = json.loads(subprocess.check_output(
        ["cargo", "metadata", "--format-version", "1", "--no-deps", "--offline"],
    ))
    members = set(metadata["workspace_members"])
    packages = {
        Path(package["manifest_path"]).parent: package
        for package in metadata["packages"] if package["id"] in members
    }
    root = Path(metadata["workspace_root"])
    changed = set()
    for path in paths:
        for parent in path.parents:
            crate = root / parent
            if crate in packages:
                changed.add(crate)
                break
        else:
            # A deleted crate or a shared input with no package owner.
            return ["--workspace"]

    # Include all dependency kinds and feature/target combinations in the declared graph.
    dependencies = {
        crate: {Path(dep["path"]) for dep in package["dependencies"] if dep.get("path")}
        for crate, package in packages.items()
    }
    while True:
        expanded = changed | {crate for crate, deps in dependencies.items() if deps & changed}
        if expanded == changed:
            break
        changed = expanded

    return [
        arg for name in sorted(packages[crate]["name"] for crate in changed)
        for arg in ("-p", name)
    ]


def main(argv):
    parser = argparse.ArgumentParser(
        description=__doc__,
        usage="just test-changed [--from REV] [--dry-run] [-- NEXTEST_ARGS]",
    )
    parser.add_argument("--from", dest="base", metavar="REV", help="compare REV to the working copy")
    parser.add_argument(
        "--dry-run", action="store_true", help="print the test command without running it",
    )
    split = argv.index("--") if "--" in argv else len(argv)
    args = parser.parse_args(argv[:split])

    # A rename can affect two crates. JSON keeps even filenames with newlines intact.
    diff = [
        "jj", "diff", "--no-pager", "--color", "never", "-T",
        r'json(source.path()) ++ "\n" ++ json(target.path()) ++ "\n"',
    ]
    if args.base is not None:
        diff.append(f"--from={args.base}")
    else:
        diff.extend(["-r", "@"])
    try:
        output = subprocess.check_output(diff)
        paths = {PurePosixPath(json.loads(line)) for line in output.splitlines()}
        selection = affected_args(paths)
        if selection is None:
            print("No test inputs changed.")
            return 0
        command = ["just", "test", *selection, *argv[split + 1:]]
        print(shlex.join(command), flush=True)
        if not args.dry_run:
            subprocess.run(command, check=True)
    except subprocess.CalledProcessError as error:
        return error.returncode if error.returncode >= 0 else 128 - error.returncode
    except OSError as error:
        print(f"test-changed: {error}", file=sys.stderr)
        return 1
    except KeyboardInterrupt:
        return 130
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
