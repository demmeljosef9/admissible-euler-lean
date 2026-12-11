"""Check manuscript integrity and the project's small, explicit source contract."""

import hashlib
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parents[1]
baseline = json.loads((root / "paper/BASELINE.json").read_text())
for entry in baseline["files"]:
    data = (root / entry["path"]).read_bytes()
    if len(data) != entry["bytes"] or hashlib.sha256(data).hexdigest() != entry["sha256"]:
        raise SystemExit(f"Manuscript baseline mismatch: {entry['path']}")
for path in root.rglob("*.lean"):
    if ".lake" in path.parts or ".git" in path.parts:
        continue
    if path.is_symlink():
        raise SystemExit(f"Lean source must be a regular file: {path}")
    text = path.read_text()
    if path.name != "lakefile.lean" and not re.match(r"\s*module\b", text):
        raise SystemExit(f"Missing module header: {path.relative_to(root)}")
    if len(text.splitlines()) > 10_000:
        raise SystemExit(f"Lean source exceeds the line limit: {path.relative_to(root)}")
challenge = root / "Challenge.lean"
if len(challenge.read_text().splitlines()) > 1000 or challenge.stat().st_size > 100 * 1024:
    raise SystemExit("Challenge exceeds Palomar's source limits")
if re.search(r"^\s*(?:public\s+)?import\s+(?:AdmissibleEuler|Solution)\b", challenge.read_text(), re.MULTILINE):
    raise SystemExit("Challenge imports the project proof development")
config = json.loads((root / "comparator.json").read_text())
if config["challenge_module"] != "Challenge" or config["solution_module"] != "Solution":
    raise SystemExit("Unexpected statement/proof modules")
if not config["theorem_names"]:
    raise SystemExit("Comparator theorem list is empty")
if set(config["permitted_axioms"]) - {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("Comparator permits an unexpected axiom")
if "external_kernels" in config:
    raise SystemExit("external_kernels must not occur in the submitted Comparator config")
print("Manuscript integrity and project source checks passed")
