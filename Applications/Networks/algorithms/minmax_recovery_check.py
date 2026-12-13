#!/usr/bin/env python3
"""Runs every check of the two-player recovery note (minmax-recovery.md) and fails if any fails.

The checks compare against brute force over the strategies of the minimizer, so networks stay
small; the whole run takes a few minutes.
"""

import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPTS = ["minmax_recovery_examples", "minmax_recovery_check_finiteness",
           "minmax_recovery_check_a2", "minmax_recovery_check_residual",
           "minmax_recovery_check_capping", "minmax_recovery_check_pipeline",
           "minmax_recovery_check_precision", "minmax_recovery_check_perturbation",
           "minmax_recovery_check_scaling", "minmax_recovery_check_clamps",
           "minmax_recovery_check_propagation", "minmax_recovery_check_symbolic"]


def main() -> int:
    failed = []
    for name in SCRIPTS:
        start = time.time()
        run = subprocess.run([sys.executable, os.path.join(HERE, name + ".py")], cwd=HERE,
                             capture_output=True, text=True)
        tail = run.stdout.strip().splitlines()[-1:] or ["(no output)"]
        print(f"{name}: exit {run.returncode} in {time.time() - start:.0f}s; {tail[0]}")
        if run.returncode != 0:
            failed.append(name)
            print(run.stdout[-2000:], run.stderr[-2000:])
    print("all two-player recovery checks passed" if not failed else f"FAILED: {failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
