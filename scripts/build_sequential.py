"""Compile independent targets once; leave descendants of failed targets unchecked."""

from functools import cache
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LOCAL_IMPORT = re.compile(
    r"^(?:public\s+)?import\s+(AdmissibleEuler(?:\.[A-Za-z0-9_]+)*)\s*$",
    re.MULTILINE,
)


@cache
def dependencies(target):
    source = (ROOT / (target.replace(".", "/") + ".lean")).read_text()
    direct = set(LOCAL_IMPORT.findall(source))
    return direct | {dependency for child in direct for dependency in dependencies(child)}


def main(targets):
    if not targets or len(set(targets)) != len(targets):
        raise SystemExit("Expected a nonempty list of distinct Lean module targets")
    failed, blocked = set(), set()
    for target in targets:
        blockers = dependencies(target) & (failed | blocked)
        if blockers:
            blocked.add(target)
            print(f"NOT CHECKED: {target}; failed dependencies: {', '.join(sorted(blockers))}",
                  flush=True)
            continue
        print(f"::group::Compile {target}", flush=True)
        result = subprocess.run(["/usr/bin/time", "-l", "lake", "build", target], cwd=ROOT)
        if result.returncode:
            failed.add(target)
        print("::endgroup::", flush=True)
    if failed or blocked:
        print(f"Failed targets: {', '.join(sorted(failed)) or 'none'}", flush=True)
        print(f"Unchecked dependent targets: {', '.join(sorted(blocked)) or 'none'}", flush=True)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
