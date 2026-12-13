"""Check coverage and reconstruct four-terminal certificates directly from Pauli columns.

Pipe the output of squarefree_four --audit into this program. The verifier uses
the supplied cuts, but neither the compressed inverse nor the Newton recurrence.
"""

from functools import cache
from itertools import permutations
import sys

from squarefree import _tables
from squarefree_check import verify
from squarefree_rank3 import bits, subsets


STAR = ({3, 5, 6, 7, 9, 11, 12}, {3, 5, 6, 7, 9, 11, 15})


def obstruction(last):
    """Separate Q from every sum of columns with coefficient +1 on the union."""
    right = (3, 5, 6, 7, 9, 11, last)
    adj = adjacency(right)
    odd, h, b = _tables(adj)
    full = (1 << len(adj))-1
    # Bit positions 0..3 are terminals, then the seven classes in the order above.
    plus = {135, 255, 663, 671, 1455 if last == 12 else 1487}
    minus = {143, 247, 743, 751, 1503 if last == 12 else 1471, 1983 if last == 12 else 2015}
    witness = [int(i in plus)-int(i in minus) for i in range(full+1)]
    assert sum(x*b[full ^ i] for i, x in enumerate(witness)) == -1
    assert sum(x*b[full ^ i] for i, x in enumerate(h)) == 0
    tested = 0
    for t in subsets(full):
        if not any(not i & ~t for i in plus | minus):
            continue
        kernel = [u for u in subsets(t) if not (odd[u] & (t ^ u) or odd[t ^ u] & u)]
        if not any(witness[u] for u in kernel):
            continue
        characters = {tuple((-1)**(u & f).bit_count() for u in kernel)
                      for f in subsets(t) if f.bit_count() % 2 == 0}
        assert len(characters)*2 == len(kernel)
        for values in characters:
            assert sum(v*(witness[u]+h[u]) for u, v in zip(kernel, values)) >= 0
            tested += 1
    assert tested == 29


def adjacency(right):
    return tuple(sum(1 << (i+4) for i, r in enumerate(right) if r >> j & 1)
                 for j in range(4)) + right


def direct(right, rules, stars, scaled):
    adj = adjacency(right)
    _, h, b = _tables(adj)

    @cache
    def column(t):
        if not t:
            return {0: 1}
        component = t & -t
        while True:
            old = component
            for i in bits(component):
                component |= adj[i] & t
            if component == old:
                break
        if component != t:
            return {u | v: a*z for u, a in column(component).items()
                    for v, z in column(t ^ component).items()}
        result = {0: 1, t: 1}
        active = classes = odd = 0
        for i in bits(t & ~15):
            r = adj[i] & t
            if r.bit_count() >= 2:
                active |= r
                classes |= 1 << r
                odd ^= 1 << r
        if not active:
            return result
        for x, y, multiplier in rules[active, classes, odd]:
            side = x
            for i in bits(t & ~15):
                r = adj[i] & t
                selected = x & r if r.bit_count() == 1 else y >> r & 1
                if selected:
                    side |= 1 << i
            assert side not in result
            result[side] = -h[t]*h[side]*multiplier
        return result

    def eliminate(residual):
        for t in range(len(b)-1, 0, -1):
            for u, sign in column(t).items():
                if u != t:
                    residual[u] -= sign*residual[t]

    terms = []
    residual = b[::-1]
    eliminate(residual)
    assert residual[0] == 0
    if scaled is not None:
        assert [v << len(set(right)) for v in residual] == scaled
    # Subtract the correcting columns in the original stabilizer coordinates,
    # then eliminate a second time. This avoids the aggregated cost formulas.
    if stars:
        classes = {r: sum(1 << (4+j) for j, d in enumerate(right) if d == r)
                   for r in right}
        residual = b[::-1]
        for triple, pair_type, copies in stars:
            assert pair_type.bit_count() == 2 and triple.bit_count() == 3
            assert pair_type & triple == pair_type and copies >= 0
            # Only the two internal classes may be doubled. All external
            # degrees are therefore one in the low basis for this correction.
            assert all(right.count(r) == 1 for r in classes if r not in (triple, pair_type))
            if not copies:
                continue
            for mark in subsets(classes[triple]):
                if not mark:
                    continue
                for pair in subsets(classes[pair_type]):
                    if (mark ^ pair).bit_count() % 2:
                        continue
                    x, y = triple | mark, pair_type | pair
                    sign = (-1)**pair.bit_count()
                    group = {0: 1, x: -1, y: -sign, x ^ y: sign}
                    terms.append((copies, group))
                    for u, coeff in group.items():
                        residual[u] -= copies*coeff
        eliminate(residual)
    assert residual[0] == 0 and min(residual[16:]) >= 0
    terms.extend((value, column(t)) for t, value in enumerate(residual) if t >= 16 and value)

    # Only the terminal coordinates can still need sign reversals.
    left = residual[:16]
    for t in range(15, 0, -1):
        if left[t] < 0:
            parent = max((t ^ (1 << i) for i in bits(t)), key=left.__getitem__)
            assert left[parent] >= -2*left[t]
            left[parent] += 2*left[t]
            signed = {u: (-1 if u & (t ^ parent) else 1) for u in subsets(t)}
            terms.append((-left[t], signed))
        elif left[t]:
            terms.append((left[t], column(t)))
    verify(adj, terms)
    return len(residual)


def coverage(templates):
    covered = set()
    for p in permutations(range(4)):
        images = [sum(1 << p[i] for i in bits(r)) for r in range(16)]
        for types in templates:
            covered.update(subsets(sum(1 << images[r] for r in types)))
    counts = [sum(mask.bit_count() == d for mask in covered) for d in range(12)]
    assert counts == [1, 11, 55, 165, 330, 462, 462, 330, 165, 10, 1, 0]
    assert sum(1 << r for r in range(15) if r.bit_count() >= 2) in covered
    print("Covered labelled neighbourhood sets by size", counts)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    templates = []
    for last in (12, 15):
        obstruction(last)
    print("Verified both separating functionals.")
    total = extra = 0
    for line in sys.stdin:
        tag, *data = line.split()
        values = tuple(map(int, data))
        if tag == "G":
            right = values
            rules = {}
            stars = []
        elif tag == "S":
            stars.append(values)
        elif tag == "R":
            assert len(values) % 3 == 0
            rules[values[:3]] = [values[i:i+3] for i in range(3, len(values), 3)]
        else:
            assert tag == "C"
            total += direct(right, rules, stars, list(values))
            if set(right) in STAR:
                extra += direct(right+(3, 7), rules, stars, None)
            templates.append(set(right))
    print(f"Matched {total:,} coordinates on {len(templates)} graphs.")
    print(f"Verified {extra:,} additional coordinates on two graphs with repeated classes.")
    assert total == 65536 and extra == 16384
    coverage(templates)


if __name__ == "__main__":
    main()
