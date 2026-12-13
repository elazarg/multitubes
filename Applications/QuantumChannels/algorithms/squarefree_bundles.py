"""Integer proof for three terminals, arbitrary parallel paths and common neighbours.

See squarefree-bundles.md. Terminals have bits 1,2,4. The three sides have
bits 1,2,4 in order 01,02,12. Colours 0 and 1 represent all terminal
colourings up to permutation and colour exchange. Hubs require colour 0.
"""

from functools import cache
from itertools import product
from math import factorial, gcd, prod

import numpy as np

from squarefree_rank3 import bits, partitions, rays, subsets


ENDS = (3, 5, 6)
SIDES = ((0, 1), (0, 2), (1, 2))
UNIT = (1,) * 5 + (0,) * 8


def multiply(a, b):
    """Parallel product of two 13-entry vectors, discarding incompatible marks."""
    row = [x*y for x, y in zip(a[:5], b[:5])] + [0]*8
    for i in range(4, 13):
        for j in range(4, 13):
            if not a[i] or not b[j] or i == j == 4:
                continue
            if i == 4 or j == 4:
                k = max(i, j)
            else:
                u, v = (i-5) % 4, (j-5) % 4
                if u != v and (1 in (u, v) or min(u, v) >= 2):
                    continue
                k = 5 + max(u, v) + 4*((i < 9) == (j < 9))
            row[k] += a[i]*b[j]
    return tuple(row)


@cache
def generators(x, y, a, b):
    """Conic generators for any number of paths. Use a direct edge at most once."""
    result = {UNIT}
    for row in rays(x, y, a, b, True).tolist():
        r = tuple(row) + (0,)*4
        options = [r]
        if r[1] >= 0 and any(r[5:]):
            square = multiply(r, r)
            options.append(tuple(u-v for u, v in zip(square, r)) if r[4] else square)
        new = set()
        for s, t in product(result, options):
            v = multiply(s, t)
            factor = gcd(*v)
            if factor:
                new.add(tuple(i//factor for i in v))
        result.update(new)
    return np.array(sorted(result), dtype=np.int64)


def rows(colour, marks):
    return [generators(colour >> x & 1, colour >> y & 1, marks >> x & 1, marks >> y & 1)
            for x, y in SIDES]


def population(n):
    """Represent zero, positive odd and positive even by 0,1,2."""
    return 2 - n % 2 if n else 0


def terminals(sides):
    return ENDS[bits(sides)[0]] if sides.bit_count() == 1 else 7 if sides else 0


@cache
def cuts(colour, present, sides, odd, hubs):
    """Proper sides as (crossed bundles, kept terminals, keep hubs, inverse multiplier).

    'present' is restricted to the connected component. The other side of
    a single split has inverse multiplier h when the first has multiplier 1.
    """
    h = (-1)**(present.bit_count() + odd.bit_count() + hubs*(present.bit_count()+1))

    def split(f, x, y):
        return ((f, x, y, 1), (f, present ^ x, int(bool(hubs)) ^ y, h))

    if hubs:
        if present.bit_count() == 1:
            return ()
        if present.bit_count() == 2:
            return split(sides, present, 0) if h == 1 else ()
        if not sides:
            return ()
        if sides.bit_count() == 1:
            if not odd:
                return split(sides, present, 1)
            return split(sides if hubs == 1 else 0, terminals(sides), 0)

    # With at least two occupied sides the hubs, if present, follow all terminals.
    feasible = []
    for f in subsets(sides):
        if not f or f & odd not in (0, 7):
            continue
        for x in subsets(present):
            if all((ENDS[i] & (x ^ (colour if f >> i & 1 else 0))).bit_count() % 2 == 0
                   for i in bits(sides)):
                feasible.append((f, x))
    if h == 1:
        f, x = max(feasible, key=lambda fx: (fx[0].bit_count(), -fx[0]))
        return split(f, x, int(bool(hubs and x)))
    if not odd and sides.bit_count() >= 2:
        joint = 1 if sides == 7 else 7 ^ ENDS[bits(7 ^ sides)[0]]
        return tuple((f, x, int(bool(hubs and x)), (-1)**(f.bit_count() + bool(x & joint)))
                     for f, x in feasible)
    return ()


@cache
def inverse(colour, marks, types, present, hubs, hub_marks):
    """Normalized inverse g. Hub marks are 0 for none, 1 for all and 2 for mixed."""
    sides = sum(1 << i for i, t in enumerate(types) if t >= 0)
    if not hubs:
        present = terminals(sides)
        marks &= present
    if not present:
        return 1
    if not marks and not hub_marks and all(types[i] % 4 == 0 for i in bits(sides)):
        return 1
    if marks == present and (not hubs or hub_marks == 1):
        if all(types[i] % 4 == 1 for i in bits(sides)):
            return 1
    odd = sum(1 << i for i in bits(sides) if types[i] < 4)
    value = 0
    for f, x, y, sign in cuts(colour, present, sides, odd, hubs):
        if marks & ~x or (hub_marks and not y):
            continue
        remaining = [-1]*3
        for i in bits(sides):
            if f >> i & 1:
                retained = 1 ^ ((x ^ colour) >> SIDES[i][0] & 1)
                if types[i] % 4 not in (0, 2+retained):
                    break
            elif x & ENDS[i]:
                remaining[i] = types[i]
            elif types[i] % 4:
                break
        else:
            value += sign * inverse(colour, marks, tuple(remaining), x, hubs*y, hub_marks)
    return value


@cache
def form(colour, marks, marked_hubs):
    """Twice the trilinear coefficient, grouped by exponential base in the unmarked hub count."""
    result = np.zeros((9, 13, 13, 13), dtype=object)
    possible = [tuple(map(int, np.flatnonzero(row[:, 5:].any(axis=0))))
                for row in rows(colour, marks)]
    free = 7 ^ marks
    for added in subsets(free):
        present = marks | added
        eligible = sum(1 << i for i, ends in enumerate(ENDS) if not ends & ~present)
        for blocks in partitions(free ^ added):
            weight = (-1)**(len(blocks) + free.bit_count()) * factorial(len(blocks))
            incomplete = []
            for i, (x, y) in enumerate(SIDES):
                status = (present >> x & 1) + 2*(present >> y & 1)
                same = any(b & ENDS[i] == ENDS[i] for b in blocks)
                incomplete.append(status + 1 if status else int(same))
            d = 1 + 2*sum(b.bit_count() % 2 for b in blocks)
            w = (-1)**(1 + added.bit_count())
            for complete in subsets(eligible):
                options = [ts if complete >> i & 1 else (-1,) for i, ts in enumerate(possible)]
                for types in product(*options):
                    index = tuple(5+t if t >= 0 else k for k, t in zip(incomplete, types))
                    g = []
                    for j in range(1 if colour else 3):
                        n = population(marked_hubs+j)
                        status = 0 if not marked_hubs else 1 if not j else 2
                        g.append(inverse(colour, marks, types, present, n, status))
                    if colour:  # No hubs, including no unmarked ones.
                        result[(1,)+index] += 2*weight*g[0]
                    else:
                        result[(d,)+index] += 2*weight*(g[0]-g[2])
                        result[(d+w,)+index] += weight*(g[2]+g[1])
                        result[(d-w,)+index] += weight*(g[2]-g[1])
    return result


def verify(colour):
    count = bound = 0
    for m in subsets(7):
        factors = rows(colour, m)
        scale = prod(int(abs(row).max()) for row in factors)
        for h in range(1 if colour else 3):
            coefficients = form(colour, m, h)
            bases = [b for b in range(9) if coefficients[b].any()]
            polynomial = [1]*9
            for base in bases:
                table = sum(polynomial[b]*coefficients[b] for b in bases)
                # Python integers up to this point. Bound all intermediate absolute sums.
                bound = max(bound, int(abs(table).sum())*scale)
                if bound >= 2**63:
                    raise OverflowError(bound)
                values = table.astype(np.int64)
                for row in factors:
                    values = np.tensordot(values, row, axes=(0, 1))
                if values.min() < 0:
                    raise ValueError((colour, m, h, base, values.min()))
                count += values.size
                polynomial = [v*(i-base) for i, v in enumerate(polynomial)]
    return count, bound


if __name__ == "__main__":
    for c in (0, 1):
        tests, limit = verify(c)
        print(f"Colour mask {c} verified {tests:,} entries with absolute sum bound {limit:,}.")
