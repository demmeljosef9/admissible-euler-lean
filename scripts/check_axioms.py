"""Fail unless every explicitly requested Lean axiom report is present and allowed."""

import json
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parents[1]
source = (root / "scripts/Audit.lean").read_text()
expected = re.findall(r"^#print axioms ([A-Za-z0-9_.]+)$", source, re.MULTILINE)
if not expected or len(expected) != len(set(expected)):
    raise SystemExit("The audit target list is empty or contains duplicates")
text = pathlib.Path(sys.argv[1]).read_text()
text = re.sub(r"\x1b\[[0-9;]*m", "", text)
pattern = re.compile(
    r"['‘]?([A-Za-z0-9_.]+)['’]?\s+"
    r"(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    re.MULTILINE,
)
reports = {}
allowed = {"propext", "Classical.choice", "Quot.sound"}
for match in pattern.finditer(text):
    name = match.group(1)
    if name not in expected:
        continue
    if name in reports:
        raise SystemExit(f"Duplicate axiom report for {name}")
    axioms = [part.strip() for part in (match.group(2) or "").split(",") if part.strip()]
    forbidden = set(axioms) - allowed
    if forbidden:
        raise SystemExit(f"Forbidden axioms for {name}: {sorted(forbidden)}")
    reports[name] = axioms
missing = set(expected) - reports.keys()
if missing:
    raise SystemExit(f"Missing axiom reports: {sorted(missing)}")
destination = root / "verification/axioms.json"
destination.parent.mkdir(exist_ok=True)
destination.write_text(json.dumps({"allowed": sorted(allowed), "declarations": reports}, indent=2) + "\n")
print(f"Axiom audit passed for {len(reports)} declarations")
