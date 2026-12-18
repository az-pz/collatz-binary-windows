"""Rebuild the library and check the named proof closures with three kernels."""

import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = [
    "Collatz." + name
    for name in """
    Cycle.forward Cycle.backward Cycle.distance_even Cycle.distance_pos
    Cycle.agree_mod Cycle.interval Cycle.all_shifts Cycle.order_bound
    Cycle.log_gap Cycle.period_gap Cycle.odds_lt Cycle.min_bound
    Cycle.height_bound Cycle.denominator Cycle.uniform_growth Cycle.order_growth
    Cycle.moderate_height Cycle.moderate_rotation_bounds Cycle.rotation_bounds
    run_lift parities_bijective flip_next run_bound three_order multiplier_collision
    target_power coalesce scale_interval leading_scales family_targets unit_extension
    family_paths rising_path path_window no_bounded_comparator Machine.controlled
    Machine.extend_pair directed_clique no_finite_wf_cover
    block_switch switch_active switch_fiber multiplier_fiber finite_scale_loss sparse_descent
    Digits.flip_avg Digits.Source.input_injective Digits.Source.start_injective
    Digits.Test.switched_gain Digits.Price.average Digits.exponential_tail
    Digits.joint_frequency Digits.sparse_block_descent
    """.split()
]


def checked(*args, **kwargs):
    proc = subprocess.run(
        ["lake", "env", *args], cwd=ROOT, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, **kwargs
    )
    output = proc.stdout.decode("utf-8")
    print(output, end="", flush=True)
    proc.check_returncode()
    return output


def audit_statements():
    commands = ["import CollatzProofs"]
    for name in TARGETS:
        commands.extend([f"#check {name}", f"#print axioms {name}"])
    text = checked("lean", "-DwarningAsError=true", "--stdin",
                   input=("\n".join(commands) + "\n").encode("utf-8"))
    for name in TARGETS:
        result = re.search(
            rf"'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
            text,
        )
        if result is None:
            raise RuntimeError(f"Missing axiom report for {name}")
        unexpected = set(re.findall(r"[^,\s]+", result.group(1) or "")) - ALLOWED
        if unexpected:
            raise RuntimeError(f"Unexpected axioms in {name}: {unexpected}")


def audit_export(path):
    # Check that the export contains actual theorems, not only references.
    names = {0: ""}
    proofs, axioms = set(), set()
    with path.open("rb") as stream:
        for line in stream:
            if not line.startswith((b'{"in":', b'{"axiom":', b'{"thm":')):
                continue
            item = json.loads(line)
            if "in" in item:
                part = item.get("str", item.get("num"))
                prefix = names[part["pre"]]
                suffix = str(part.get("str", part.get("num")))
                names[item["in"]] = f"{prefix}.{suffix}" if prefix else suffix
            elif "axiom" in item:
                axioms.add(names[item["axiom"]["name"]])
            else:
                proofs.add(names[item["thm"]["name"]])
    missing = set(TARGETS) - proofs
    if missing or axioms != ALLOWED:
        raise RuntimeError(f"Missing proofs: {missing}; export axioms: {axioms}")
    print(f"Export: {len(TARGETS)} named theorems; axioms: {', '.join(sorted(axioms))}", flush=True)


def main():
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    subprocess.run(["lake", "build", "CollatzProofs"], cwd=ROOT, check=True)
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {version}," not in checked("lean", "--version"):
        raise RuntimeError("The Lean release does not match lean-toolchain")
    audit_statements()
    replay = checked("leanchecker", "-v", "CollatzProofs")
    for source in [ROOT / "CollatzProofs.lean", *sorted((ROOT / "CollatzProofs").glob("*.lean"))]:
        module = ".".join(source.relative_to(ROOT).with_suffix("").parts)
        if f"replaying {module}" not in replay.splitlines():
            raise RuntimeError(f"Missing kernel replay: {module}")
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        export = Path(folder) / "proofs.jsonl"
        with export.open("wb") as out:
            subprocess.run(["lake", "env", "leanexport", "CollatzProofs", "--", *TARGETS],
                           cwd=ROOT, stdout=out, check=True)
        audit_export(export)
        first = checked("lean4lean", "--import", str(export))
        if not re.search(r"checked [1-9]\d* declarations", first, re.IGNORECASE):
            raise RuntimeError("Lean4Lean did not confirm the export")
        with export.open("rb") as data:
            second = checked("nanoda_bin", "nanoda.json", stdin=data)
        if not re.search(r"Checked [1-9]\d* declarations with no errors", second):
            raise RuntimeError("Nanoda did not confirm the export")
    print("PASS: Lean kernel replay, axiom audit, Lean4Lean and Nanoda.")


if __name__ == "__main__":
    main()
