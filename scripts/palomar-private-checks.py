#!/usr/bin/env python3
"""Private project CI using unmodified, revision-pinned Palomar components.

This adapter is not Palomar's full preflight. In particular, ordinary project
builds here do not establish its canonical Challenge dependency provenance,
candidate-build confinement, public source intake, or standard runner profile.
The public reusable workflow provides those additional checks after publication.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

PIPELINE_COMMIT = "e54accd4d2753bddebc7a485cad6f6ca73ec6df5"
SOURCE = Path(__file__).resolve().parents[1]


def now():
    return dt.datetime.now(dt.UTC).isoformat()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def capture(argv, cwd=SOURCE):
    return subprocess.run(argv, cwd=cwd, check=True, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          timeout=60).stdout.strip()


def clean_commit(path):
    commit = capture(["git", "rev-parse", "HEAD"], path)
    capture(["git", "diff", "--exit-code", "HEAD", "--"], path)
    return commit


def save(report, output):
    report["updated_at"] = now()
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")


def stage(report, output, name):
    report["stage"] = name
    save(report, output)
    print(f"\nPrivate CI: {name}", flush=True)


def run_logged(argv, output, filename, started, budget):
    remaining = int(budget - (time.time() - started) - 60)
    if remaining <= 0:
        raise RuntimeError("Private CI execution budget exhausted")
    log = output / filename
    print("Running: " + " ".join(map(str, argv)), flush=True)
    with log.open("w") as stream:
        result = subprocess.run(argv, cwd=SOURCE, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=remaining)
    print(log.read_text(), flush=True)
    if result.returncode:
        raise RuntimeError(f"{filename}: command exited {result.returncode}")


def readiness(v, report, output):
    from scripts.submission_contract import (
        declared_orcids, load_formalization_metadata, normalized_provenance,
    )

    stage(report, output, "metadata-license-source")
    metadata_path = SOURCE / "formalization.yaml"
    metadata = load_formalization_metadata(metadata_path)
    provenance = normalized_provenance(metadata)
    report["metadata"] = {"sha256": digest(metadata_path),
                          "provenance": provenance}
    report["orcid_records"] = v.validate_orcid_records(declared_orcids(metadata, provenance))
    license_path = v.repository_license_file(SOURCE)
    bundle = shutil.which("bundle")
    if not bundle:
        raise RuntimeError("Bundler is required for the pinned SPDX detector")
    detected = v.detect_spdx_identifier(license_path, Path(bundle))
    declared = metadata["project"]["license"]
    report["license"] = {"path": license_path.name, "sha256": digest(license_path),
                         "declared_spdx": declared, "detected_spdx": detected}
    if detected != declared:
        raise RuntimeError(f"License mismatch: metadata {declared}, detector {detected}")
    v.validate_preservable_git_checkout(SOURCE, "Project checkout")
    v.reject_committed_build_artifacts(SOURCE)
    size = v.tree_size(SOURCE)
    report["source_bytes"] = size
    if size > v.MAX_SOURCE_BYTES:
        raise RuntimeError("Source checkout exceeds Palomar's size cap")
    evidence, issues = v.inspect_lean_sources(SOURCE)
    report["source_requirements"] = evidence
    if issues:
        raise v.FormalizationValidationError(issues)
    config = v.load_comparator_config(SOURCE / "comparator.json")
    report["comparator"] = config
    challenge = SOURCE / v.module_source_suffix(config["challenge_module"])
    challenge_bytes = challenge.stat().st_size
    challenge_lines = len(challenge.read_text(encoding="utf-8").splitlines())
    report["challenge_size"] = {"bytes": challenge_bytes, "lines": challenge_lines}
    if challenge_bytes > v.MAX_CHALLENGE_BYTES or challenge_lines > v.MAX_CHALLENGE_LINES:
        raise RuntimeError("Challenge exceeds Palomar's size cap")
    report["dependencies"] = v.manifest_packages(SOURCE)
    report["toolchain"] = (SOURCE / "lean-toolchain").read_text().strip()
    v.supported_toolchain(report["toolchain"])


def comparator(v, args, report, output):
    from scripts.checker_updates import bundled_checkers, materialize_checkers

    started = float(os.environ.get("PALOMAR_JOB_STARTED_AT", time.time()))
    v.install_execution_deadline(started, args.budget_seconds)
    report["execution_budget_seconds"] = args.budget_seconds
    report["effective_memory_bytes"] = v.effective_memory_bytes()
    toolchain = (SOURCE / "lean-toolchain").read_text().strip()
    v.supported_toolchain(toolchain)
    report["toolchain"] = toolchain
    prefix = Path(capture(["lean", "--print-prefix"])).resolve(strict=True)
    bundled = v.toolchain_tools(prefix)
    bwrap = v.configure_bwrap(args.bwrap)
    config = v.load_comparator_config(SOURCE / "comparator.json")
    report["comparator"] = config
    report["comparator_sha256"] = digest(SOURCE / "comparator.json")
    report["tool_digests"] = v.tool_digests(bundled, bwrap)
    primitives = v.primitive_targets(prefix)
    kernels = v.protected_kernels(bundled)
    protected = {key: value for key, value in config.items() if key != "enable_nanoda"}
    protected["external_kernels"] = kernels
    targets = v.comparator_export_targets(protected, primitives)
    report["export_targets"] = targets
    environment = {"LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                   "PATH": f"{prefix / 'bin'}:/usr/bin:/bin", "LEAN_ABORT_ON_PANIC": "1"}
    executable_paths = sorted({prefix, bwrap, *(p.resolve() for p in
        [Path("/usr"), Path("/bin"), Path("/lib"), Path("/lib64")] if p.exists())})
    with tempfile.TemporaryDirectory(prefix="admissible-private-checks-") as temporary:
        work = Path(temporary).resolve()
        stage(report, output, "authenticate-checkers")
        checkers, revisions = materialize_checkers(toolchain, bundled_checkers(prefix),
                                                   work / "checkers")
        report["checker_revisions"] = revisions
        protected_path = work / "comparator.json"
        v.write_json(protected_path, protected)
        tools = v.tool_snapshot([*bundled.values(), *checkers.values(), bwrap,
                                 protected_path, *sorted((args.pipeline / "scripts").glob("*.py"))])
        stage(report, output, "positive-and-negative-controls")
        v.comparator_preflight(
            work, lean=bundled["lean"], leanexport=bundled["leanexport"],
            lake=bundled["lake"], lean_prefix=prefix, bwrap=bwrap, kernels=kernels,
            primitives=primitives, environment=environment, executable_paths=executable_paths,
            tools=tools, timeout=300, checkers=checkers, nanoda_binary=bundled["nanoda_bin"],
        )
        report["positive_and_negative_controls"] = "pass"
        exports = {}
        for role, modules in (("challenge", [config["challenge_module"]]),
                              ("solution", ["AdmissibleEuler", config["solution_module"]])):
            stage(report, output, f"{role}-build")
            run_logged([str(bundled["lake"]), "build", *modules], output,
                       f"{role}-build.log", started, args.budget_seconds)
            # Each module is imported into its own export process. The frozen
            # Challenge export is made before any Solution build is requested.
            lean_path = capture([str(bundled["lake"]), "env", "printenv", "LEAN_PATH"])
            paths = [(SOURCE / item).resolve() for item in lean_path.split(os.pathsep) if item]
            for path in paths:
                # Lake includes output directories for packages whose modules
                # this target never imports. They need not exist yet; Lean
                # simply continues searching the remaining entries.
                if not (path.is_relative_to(SOURCE) or path.is_relative_to(prefix)):
                    raise RuntimeError(f"Unexpected Lean library path: {path}")
            environment["LEAN_PATH"] = os.pathsep.join(map(str, paths))
            stage(report, output, f"{role}-export")
            exported = work / f"{role}.export"
            proc = v.export_module(
                config[f"{role}_module"], targets, output=exported,
                leanexport=bundled["leanexport"], cwd=SOURCE, environment=environment,
                readable_paths=[SOURCE, *v.system_readable_paths()],
                executable_paths=executable_paths, tools=tools, timeout=args.budget_seconds,
            )
            (output / f"{role}-export.log").write_text(proc.stderr)
            if proc.returncode:
                raise v.export_failure(proc, module=config[f"{role}_module"],
                    palomar_owned=False, configured_targets=set(config["theorem_names"])
                    | set(config.get("definition_names", [])))
            v.verify_export(exported)
            tools[exported] = digest(exported)
            exports[role] = exported
            report[f"{role}_export"] = {"sha256": digest(exported), "bytes": exported.stat().st_size}
        stage(report, output, "full-axiom-audit")
        run_logged([str(bundled["lake"]), "env", "lean", "scripts/Audit.lean"], output,
                   "axioms.log", started, args.budget_seconds)
        run_logged([sys.executable, "scripts/check_axioms.py", str(output / "axioms.log")],
                   output, "axiom-check.log", started, args.budget_seconds)
        shutil.copyfile(SOURCE / "verification/axioms.json", output / "axioms.json")
        audit = json.loads((output / "axioms.json").read_text())
        report["axiom_audit"] = {"count": len(audit["declarations"]), "allowed": audit["allowed"],
                                  "sha256": digest(output / "axioms.json")}
        stage(report, output, "statement-definition-axiom-and-Lean-kernel-comparison")
        proc = v.judge_exports(
            lake=bundled["lake"], config=protected_path, challenge_export=exports["challenge"],
            solution_export=exports["solution"], scratch=work / "judge", bwrap=bwrap,
            lean_prefix=prefix, environment=environment, tools=tools, timeout=args.budget_seconds,
        )
        log = proc.stdout + "\n" + proc.stderr
        (output / "comparator.log").write_text(log)
        print(log, flush=True)
        verdict = v.comparator_verdict(proc.returncode, log)
        if verdict is not None:
            raise verdict
        if "Your solution is okay!" not in log:
            raise RuntimeError("Comparator exited without the expected acceptance marker")
        report["accepted_kernels"] = ["Lean default"]
        stage(report, output, "mandatory-second-kernel")
        deciding, attempts = v.second_kernel(
            checkers=checkers, solution_export=exports["solution"], scratch=work / "second-kernel",
            lean_prefix=prefix, environment=environment, tools=tools,
        )
        report["kernel_attempts"] = attempts
        if deciding["status"] != "accepted":
            raise RuntimeError(f"Mandatory second kernel: {deciding['status']}: {deciding['reason']}")
        report["accepted_kernels"].append(deciding["name"])
        stage(report, output, "advisory-NanoDa")
        advisory = v.replay_nanoda(
            binary=bundled["nanoda_bin"], solution_export=exports["solution"], scratch=work / "nanoda",
            lean_prefix=prefix, environment=environment, tools=tools,
            permitted_axioms=protected["permitted_axioms"],
        )
        report["kernel_attempts"].append(advisory)
        if advisory["status"] == "rejected":
            raise RuntimeError("NanoDa rejected the exported proof")
        if advisory["status"] == "accepted":
            report["accepted_kernels"].append("nanoda")
        else:
            report["warnings"].append(f"Advisory NanoDa: {advisory['status']}: {advisory['reason']}")
        v.verify_tool_snapshot(tools)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("readiness", "comparator"))
    parser.add_argument("--pipeline", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--bwrap", type=Path)
    parser.add_argument("--budget-seconds", type=int, default=9900)
    args = parser.parse_args()
    args.pipeline = args.pipeline.resolve(strict=True)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    report = {"schema_version": 1, "kind": f"private-{args.mode}", "status": "running",
              "official_full_preflight": False, "official_execution_profile": False,
              "started_at": now(), "pipeline_commit": PIPELINE_COMMIT, "warnings": [],
              "limitations": ["Project Lake builds and caches; no canonical Challenge provenance audit",
                              "Private authenticated checkout; no public-source intake check",
                              "Project runner and budget; not the official full execution profile"],
              "run_url": f"{os.environ.get('GITHUB_SERVER_URL', 'https://github.com')}/"
                         f"{os.environ.get('GITHUB_REPOSITORY', '')}/actions/runs/"
                         f"{os.environ.get('GITHUB_RUN_ID', '')}",
              "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    save(report, output)
    try:
        report["source"] = {"repository": os.environ.get("GITHUB_REPOSITORY"),
                            "commit": clean_commit(SOURCE)}
        if clean_commit(args.pipeline) != PIPELINE_COMMIT:
            raise RuntimeError("PalomarSubmission checkout does not match the reviewed pin")
        report["policy_sha256"] = {name: digest(args.pipeline / name) for name in
            ["toolchains.json", "checker-revisions.json", "verification-profile.json"]}
        report["input_sha256"] = {name: digest(SOURCE / name) for name in
            ["lean-toolchain", "lake-manifest.json", "comparator.json"]}
        sys.path.insert(0, str(args.pipeline))
        from scripts import verify_submission as verifier
        if verifier.ROOT.resolve() != args.pipeline:
            raise RuntimeError("Imported verifier is not the pinned checkout")
        if args.mode == "readiness":
            readiness(verifier, report, output)
        else:
            if args.bwrap is None:
                raise RuntimeError("Comparator mode requires --bwrap")
            comparator(verifier, args, report, output)
        if clean_commit(SOURCE) != report["source"]["commit"]:
            raise RuntimeError("Source commit changed during checking")
        report.update(status="pass", stage="complete")
        return 0
    except Exception as error:
        report["status"] = "fail"
        report["error"] = {"message": str(error), "type": type(error).__name__,
                           "code": getattr(error, "code", None), "detail": getattr(error, "detail", None)}
        print(f"Private CI failed: {error}", file=sys.stderr, flush=True)
        return 1
    finally:
        report["finished_at"] = now()
        # The workflow's tee is still writing its outer transcript here. Hash
        # only completed inner logs; Actions hashes the whole artifact afterward.
        report["log_sha256"] = {path.name: digest(path) for path in sorted(output.glob("*.log"))
                                if path.name not in {"run.log", "readiness.log"}}
        save(report, output)


if __name__ == "__main__":
    raise SystemExit(main())
