"""Compare the squarefree block enumeration with nauty, up to isomorphism."""

from shutil import which
from subprocess import run

from squarefree_check import blocks


def executable(name):
    """Accept both upstream names and the Debian/Ubuntu package prefix."""
    for candidate in (name, "nauty-" + name):
        path = which(candidate)
        if path:
            return path
    raise SystemExit(f"Install nauty and put {name} or nauty-{name} on PATH.")


def graph6(adjacency):
    """Encode the strict upper triangle by columns, for graphs of order at most 62."""
    n = len(adjacency)
    if not 1 <= n <= 62:
        raise ValueError("Expected the short graph6 order encoding.")
    bits = "".join(str(adjacency[j] >> i & 1) for j in range(n) for i in range(j))
    bits += "0" * (-len(bits) % 6)
    data = bytes(63 + int(bits[k:k + 6], 2) for k in range(0, len(bits), 6))
    return bytes([63 + n]) + data + b"\n"


def main():
    geng, labelg = executable("geng"), executable("labelg")

    def canonical(data):
        labels = run([labelg, "-qg"], input=data, capture_output=True, check=True).stdout
        lines = labels.splitlines()
        if len(lines) != len(data.splitlines()) or len(set(lines)) != len(lines):
            raise ValueError("Missing or duplicate canonical labels.")
        return set(lines)

    total = 0
    for n in range(4, 11):
        reference = run([geng, "-qbC", str(n)], capture_output=True, check=True).stdout
        expected = canonical(reference)
        actual = canonical(b"".join(graph6(graph) for graph in blocks(n)))
        if not expected or actual != expected:
            raise ValueError(f"Order {n}: missing {expected - actual}, extra {actual - expected}")
        total += len(expected)
        print(f"Order {n}: {len(expected)} matching classes.")
    print(f"Matched {total} distinct classes with nauty.")


if __name__ == "__main__":
    main()
