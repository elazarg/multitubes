"""Reconstruct four-terminal certificates directly from Pauli columns.

Pipe the output of squarefree_four --audit into this program. The verifier uses
the supplied cuts, but neither the compressed inverse nor the Newton recurrence.
"""

from functools import cache
from itertools import product
import sys

from squarefree import _tables
from squarefree_check import verify
from squarefree_rank3 import bits, subsets


def count_rows(left, masks):
    """Count low coefficients via row spans instead of enumerating allowed deletions."""
    tally = 0
    for m in range(1 << left):
        for h in range(1 << len(masks)):
            if not m and not h:
                continue
            subspace = {0}
            for i, r in enumerate(masks):
                if h >> i & 1:
                    subspace |= {v ^ (r & ~m) for v in subspace}
            # A free terminal vanishes on the entire kernel exactly when
            # its coordinate vector belongs to the span of the marked rows.
            if any(1 << i in subspace for i in range(left)):
                continue
            degrees = len(masks) - (h.bit_count() if m == 15 else 0)
            tally += 2**h.bit_count()*3**degrees
    return tally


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


def triangular(right, rules):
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

    return b[::-1], column, eliminate


def check_leaves(right, rules, original, terms):
    """Attach two leaves at terminal 1 and verify the lifted repair and the remainder."""
    extended = right + (1, 1)
    values, column, eliminate = triangular(extended, rules)
    eliminate(values)
    size = len(original)
    leaves = 3*size
    for t, value in enumerate(values):
        if t & 1:
            assert value == original[t % size]
        elif not t & leaves:
            assert value == 4*original[t]
        else:
            assert value >= 0
    lifted = [(copies, {(u | subset if u & 1 else u): sign for u, sign in group.items()})
              for subset in subsets(leaves) for copies, group in terms]
    lifted.extend((v, column(t)) for t, v in enumerate(values) if v and t & leaves and not t & 1)
    verify(adjacency(extended), lifted)
    print(f"Verified the leaf extension on {len(values):,} additional coordinates.", flush=True)


def direct(right, rules, stars, exchanges, scaled):
    adj = adjacency(right)
    original, column, eliminate = triangular(right, rules)
    terms = []
    residual = original.copy()
    eliminate(residual)
    assert residual[0] == 0
    if scaled is not None:
        assert [v << len(set(right)) for v in residual] == scaled
    # Subtract the correcting columns in the original stabilizer coordinates,
    # then eliminate a second time. This avoids the aggregated cost formulas.
    classes = {r: sum(1 << (4+j) for j, d in enumerate(right) if d == r)
               for r in right}
    uncorrected = residual
    residual = original.copy()

    def subtract(copies, group):
        terms.append((copies, group))
        for u, coeff in group.items():
            residual[u] -= copies*coeff

    for triple, pair_type, copies in stars:
        assert pair_type.bit_count() == 2 and triple.bit_count() == 3
        assert pair_type & triple == pair_type and copies > 0
        for mark in subsets(classes[triple]):
            if not mark:
                continue
            for pair in subsets(classes[pair_type]):
                if (mark ^ pair).bit_count() % 2:
                    continue
                x, y = triple | mark, pair_type | pair
                sign = (-1)**pair.bit_count()
                subtract(copies, {0: 1, x: -1, y: -sign, x ^ y: sign})

    def choices(r, odd):
        return [u for u in subsets(classes[r]) if u and u.bit_count() % 2 == odd]

    used = with_isolates = 0
    for a, leaves, odd, isolates, copies in exchanges:
        assert a.bit_count() == 2 and not odd & ~leaves
        assert isolates in (0, 1 << (15 ^ a)) and copies > 0
        selections = [choices(r, (odd >> r) & 1) for r in bits(leaves)]
        extra = choices(15 ^ a, 0) if isolates else [0]
        for h, pair, j, *parts in product(choices(15, 1), choices(a, 1), extra, *selections):
            x, y = a | sum(parts) | h, a | sum(parts) | pair
            group = {0: 1, x: -1, y: 1, x ^ y: -1}
            subtract(copies, {u | s: sign for u, sign in group.items() for s in subsets(j)})
            used += 1
            with_isolates += bool(j)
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
    if right == (3, 5, 6, 7, 9, 11, 15):
        check_leaves(right, rules, uncorrected, terms)
    if scaled is None:
        assert with_isolates > 0
    print(f"{right} verified with {used} exchanges", flush=True)
    return len(residual)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for left, expected in enumerate((9, 945, 5198499, 1296651593), 1):
        masks = [m for m in range(1, 1 << left) if left < 4 or m.bit_count() >= 2]
        assert count_rows(left, masks) == expected
    print("Verified all four coefficient counts.")
    graphs = []
    for last in (12, 15):
        obstruction(last)
    print("Verified both separating functionals.")
    total = 0
    for line in sys.stdin:
        tag, *data = line.split()
        values = tuple(map(int, data))
        if tag == "G":
            right = values
            rules = {}
            stars = []
            exchanges = []
        elif tag == "E":
            exchanges.append(values)
        elif tag == "S":
            stars.append(values)
        elif tag == "R":
            assert len(values) % 3 == 0
            rules[values[:3]] = [values[i:i+3] for i in range(3, len(values), 3)]
        else:
            assert tag in ("C", "D")
            scaled = list(values) if tag == "C" else None
            total += direct(right, rules, stars, exchanges, scaled)
            graphs.append(right)
    assert (3, 5, 6, 7, 9, 11, 15) in graphs
    assert tuple(i for i in range(16) if i.bit_count() >= 2) in graphs
    assert len(set(graphs)) == 8 and total == 110592
    print(f"Verified {total:,} coordinates on {len(graphs)} graphs.")


if __name__ == "__main__":
    main()
