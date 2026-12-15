"""Exact checks of the representative calculation for repeated neighbour types."""

import re
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from pathlib import Path

from incidence_split_check import tables, times
from joint_check import expand, partitions
from outerplanar_check import add, insert, scale
from squarefree import _tables


def multiplier(shape, full):
    """Count D singletons and O blocks in the squarefree expansion of J/Q."""
    j, k = shape.count(1), len(shape)
    budget = (2+j)*2**(k-1) if all(a % 2 for a in shape) else 0
    for d in range(j+1):
        remaining = list(shape)
        for _ in range(d):
            remaining.remove(1)
        for sizes in product(*[(0, a) for a in remaining]):
            o = sum(sizes)
            if not full and o % 2:
                continue
            if d == 1 and o in (0, 1 if full else 4):
                continue
            budget -= Q(comb(j, d), 2**d)
    return budget


def brackets():
    """Read the identities from the note, expand, and compare every shape."""
    note = Path(__file__).with_name("neighbour-types.md").read_text()
    data = note.split("```text\n")[1].split("\n```")[0]
    rows = terms = 0
    even, full = data.split("\n\n")
    for kind, limit, block in ((False, 5, even), (True, 2, full)):
        lines = block.replace("\n      +", " +").splitlines()
        assert len(lines) == limit
        for n, line in enumerate(lines, 1):
            size, formula = line.split(maxsplit=1)
            assert int(size) == n
            actual = Counter()
            for part in formula.split(" + "):
                weight, word = re.fullmatch(r"([0-9/]*) *\[([1-5bcde]+)\]", part).groups()
                w = Q(weight or 1)
                assert w > 0
                for shape, sign in expand(word):
                    assert sum(shape) == n
                    actual[shape] += w*sign
                terms += 1
            shapes = Counter(tuple(sorted(p)) for p in partitions(n))
            assert actual == Counter({p: m*multiplier(p, kind) for p, m in shapes.items()})
            rows += 1
    return rows, terms


def reciprocal(contacts, limit):
    """Use u/2 as variable. Evaluate exterior series on a two-site background."""
    k = len(contacts)
    one = (1, 0, 0, 0)
    _, ratio = tables((0, 0))
    binary = list(product(range(2), repeat=k))
    indices = list(product(range(limit+1), repeat=k))
    zero = (0,)*k

    def sub(p, q):
        return tuple(i-j for i, j in zip(p, q))

    # Form the cleared multiaffine denominator P from Q.
    poly = {}
    for p in binary:
        mask = 0
        for j, bit in enumerate(p):
            if bit:
                mask ^= contacts[j]
        poly[p] = scale((-1)**sum(p), ratio(mask))
    denom = {p: add(*(poly[q] for q in binary if min(sub(p, q)) >= 0)) for p in binary}
    v, m = {zero: one}, {}
    for p in indices:
        if p != zero:
            v[p] = scale(-1, add(*(times(denom[q], v[sub(p, q)])
                                   for q in binary[1:] if min(sub(p, q)) >= 0)))
        assert min(v[p]) >= 0
        m[p] = add(*(v[sub(p, q)] for q in binary if min(sub(p, q)) >= 0))

    # Independent direct division of Z_B/Z_H on one site of each type.
    g = (0, 0)
    for contacts_of_site in contacts:
        g = insert(g, contacts_of_site)
    inv, _ = tables(g)
    direct = times(tuple(_tables((0, 0))[1])+(0,)*(len(inv)-4), inv)
    for q in binary:
        pos = 4*sum(x << i for i, x in enumerate(q))
        assert m[q] == direct[pos:pos+4]
    checks = 0
    for p in indices:
        for q in product(*(range(i+1) for i in p)):
            assert min(add(v[p], scale(-1, times(v[q], v[sub(p, q)])))) >= 0
            checks += 1
        if min(p):
            assert min(add(m[p], scale(-1, times(m[(1,)*k], v[sub(p, (1,)*k)])))) >= 0
    return checks


def insertion():
    """For mixed odd and even groups compare the axes and phases of the signals."""
    count = 0
    for masks in product(range(8), repeat=3):
        # One group represented once and two represented by pairs.
        for chosen in range(8):
            for old in range(8):
                def word(sizes):
                    parity = old
                    edges = 0
                    axes = []
                    for size, mask in zip(sizes, masks):
                        if size % 2:
                            parity ^= mask
                        hits = (chosen & mask).bit_count()
                        edges += size*hits
                        axes.extend([hits % 2]*size)
                    phase = (2*edges+(chosen & parity).bit_count()+sum(axes)) % 4
                    return parity, axes, phase

                p, axes, phase = word((1, 0, 0))
                q, more, shifted = word((1, 2, 2))
                assert p == q and more[:1] == axes
                assert shifted == (phase+sum(more[1:])) % 4
                t, lifted, new_phase = word((3, 4, 6))
                assert t == q and lifted == [more[0]]*3+[more[1]]*4+[more[3]]*6
                assert new_phase == (shifted+sum(lifted)-sum(more)) % 4
                count += 1
    return count


def six():
    """Leading common-contact coefficient after using the five-type charge rule."""
    return sum(multiplier(tuple(sorted(p)), False) *
               prod_factorials(p) for p in partitions(6))


def prod_factorials(shape):
    # log(1/Q) has leading term (size-1)! times r**size for one common mask.
    return prod(factorial(size-1) for size in shape)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    print(*brackets(), "identities and terms")
    print(sum(reciprocal(c, 3) for c in product(range(4), repeat=3)), "reciprocal products")
    print(insertion(), "Pauli insertions")
    assert six() == Q(-42493, 64)
    print(six(), "leading coefficient at six")
