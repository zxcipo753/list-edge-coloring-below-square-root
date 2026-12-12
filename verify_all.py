#!/usr/bin/env python3
"""Run the four finite checks with the same interpreter and optimization level."""

import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
CHECKS = (
    "verify_one_third.py",
    "verify_allk_allr_aks.py",
    "verify_dp_and_total.py",
    "verify_sub_two_fifths.py",
)


def main():
    command = [sys.executable]
    if sys.flags.optimize:
        command.append("-" + "O" * sys.flags.optimize)
    command.extend(("-W", "error", "-I", "-B"))
    for name in CHECKS:
        result = subprocess.run(command + [name], cwd=ROOT, stdout=subprocess.PIPE)
        lines = result.stdout.splitlines()
        if result.returncode:
            sys.stderr.buffer.write(result.stdout)
            sys.exit(f"{name} exited with status {result.returncode}")
        if name == "verify_dp_and_total.py":
            passed = json.loads(result.stdout).get("status") == "PASS"
        else:
            passed = lines and lines[-1] == b"PASS"
        if not passed:
            sys.stderr.buffer.write(result.stdout)
            sys.exit(f"{name} did not report success")
        print(f"{name}  OK", flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
