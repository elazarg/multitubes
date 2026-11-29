#!/usr/bin/env python3
"""Runs the checks of the strong polynomiality note (minmax-strong-polynomiality.md) and fails
if any fails.

Each script compares against brute force (over strategies, policies or Min choices), so
instances stay small, and each runs its broken variants, which must fail.  The whole run takes
a few minutes; the cycle-root estimates at 200 digits take most of it.
"""

import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PREFIX = "minmax_strong_polynomiality_"
# (script, arguments): seeds and sample counts.
RUNS = [
    ("cycle_roots", ["1", "4000", "30"]),
    ("translation", ["2", "400"]),
    ("translation", ["3", "400"]),
    ("translation", ["4", "400"]),
    ("translation", ["5", "150", "4"]),
    ("limit", ["3", "200"]),
    ("proxy", ["1", "300"]),
    ("proxy", ["2", "300"]),
    ("proxy_hard", ["1", "150"]),
    ("proxy_hard", ["2", "150"]),
    ("proxy_hard", ["3", "150"]),
    ("converse", ["1", "300"]),
]


def main() -> int:
    failed = []
    for name, args in RUNS:
        start = time.time()
        run = subprocess.run([sys.executable, os.path.join(HERE, PREFIX + name + ".py"), *args],
                             cwd=HERE, capture_output=True, text=True)
        tail = run.stdout.strip().splitlines()[-2:] or ["(no output)"]
        label = f"{name} {' '.join(args)}"
        print(f"{label}: exit {run.returncode} in {time.time() - start:.0f}s")
        for line in tail:
            print(f"    {line}")
        if run.returncode != 0:
            failed.append(label)
            print(run.stdout[-2000:], run.stderr[-2000:])
    print("all strong polynomiality checks passed" if not failed else f"FAILED: {failed}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
