"""Reproduce the recorded checks, run the Lean verifier, or typeset the paper."""

import argparse
from difflib import unified_diff
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent


def checks():
    for name in ("paper_check", "pattern_check", "collatz_check"):
        script = ROOT / "checks" / f"{name}.py"
        report = ROOT / "results" / f"{name}.txt"
        print(f"Running {script.name} ...", flush=True)
        run = subprocess.run(
            [sys.executable, "-B", "-X", "utf8", str(script)],
            cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8", check=True,
        )
        expected = report.read_text(encoding="utf-8")
        if run.stdout != expected:
            diff = unified_diff(
                expected.splitlines(True), run.stdout.splitlines(True),
                fromfile=report.name, tofile="current run",
            )
            raise SystemExit("Output differs from the saved report:\n" + "".join(diff))
        print(f"PASS: matches results/{report.name}", flush=True)


def lean():
    subprocess.run(
        [sys.executable, "-X", "utf8", "verify.py"], cwd=ROOT / "lean", check=True
    )


def pdf():
    # The edition date, 2026-12-18 00:00 UTC, not the reader's build time.
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797552000")
    subprocess.run(
        ["tectonic", "--untrusted", "collatz.tex"],
        cwd=ROOT / "paper", env=env, check=True,
    )
    print("Built paper/collatz.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=("checks", "lean", "pdf", "all"))
    target = parser.parse_args().target
    for action in (checks, lean, pdf):
        if target in (action.__name__, "all"):
            action()
