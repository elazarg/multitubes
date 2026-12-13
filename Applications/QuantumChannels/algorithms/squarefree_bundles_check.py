"""Compare the three-terminal calculation with full signed stabilizer tables."""

from functools import cache
from itertools import product

import numpy as np

from squarefree_bundles import ENDS, SIDES, UNIT, cuts, form, multiply, population, terminals
from squarefree_rank3 import Core, bits, subsets
from squarefree_rank3_check import direct, signature, subdivision


def audit_rules():
    """Check every connected support type, including projected hubs on one or two terminals."""
    count = 0
    for colour in (0, 1):
        for present in range(1, 8):
            eligible = sum(1 << i for i, e in enumerate(ENDS) if not e & ~present)
            for hubs in range(1 if colour else 3):
                for sides in subsets(eligible):
                    if not hubs and present != terminals(sides):
                        continue
                    for odd in subsets(sides):
                        h = (-1)**(present.bit_count()+odd.bit_count()+hubs*(present.bit_count()+1))
                        xi = {(0, 0, 0): 1, (0, present, int(bool(hubs))): h}
                        for f, x, y, sign in cuts(colour, present, sides, odd, hubs):
                            assert not (f & ~sides or x & ~present or (y and not hubs))
                            assert (f, x, y) not in xi
                            # At each hub and terminal the crossing degree must be even.
                            across = x ^ (present if y else 0)
                            if hubs:
                                assert across.bit_count() % 2 == 0
                            parity = across if hubs == 1 else 0
                            for i in bits(sides):
                                flip = f >> i & 1
                                pattern = x ^ (colour if flip else 0)
                                assert (pattern & ENDS[i]).bit_count() % 2 == 0
                                if flip and odd >> i & 1:
                                    parity ^= ENDS[i]
                            assert not parity
                            xi[f, x, y] = -h * sign
                        assert sum(xi.values()) == 0
                        for (f, x, y), a in xi.items():
                            for (g, u, v), b in xi.items():
                                assert xi[f ^ g, x ^ u, y ^ v] == a*b
                                polar = sum((ENDS[i] & x & u).bit_count() for i in bits(odd))
                                polar += hubs*((x & u).bit_count() + y*v*present.bit_count())
                                assert polar % 2 == 0
                        count += 1
    return count


class Expanded(Core):
    """Keep a separate link for every path and for every edge incident to a hub."""

    def __init__(self, colour, multiplicities, hubs):
        self.bundles = tuple(i for i, count in enumerate(multiplicities) for _ in range(count))
        paths = tuple(SIDES[i] for i in self.bundles)
        spokes = tuple((i, 3+j) for j in range(hubs) for i in range(3))
        super().__init__(paths+spokes, colour | (((1 << hubs)-1) << 3))
        self.all_sites = (1 << (3+hubs))-1

    @cache
    def rule(self, links, sites):
        present = sites & 7
        hubs = sites >> 3
        counts = [0]*3
        for i, bundle in enumerate(self.bundles):
            if links >> i & 1:
                counts[bundle] += 1
        sides = sum(1 << i for i, n in enumerate(counts) if n)
        odd = sum(1 << i for i, n in enumerate(counts) if n % 2)
        result = []
        n = population(hubs.bit_count())
        for f, x, y, sign in cuts(self.colour & 7, present, sides, odd, n):
            kept = x | ((hubs << 3) if y else 0)
            crossed = 0
            for i in bits(links):
                if i < len(self.bundles):
                    flip = f >> self.bundles[i] & 1
                else:
                    flip = (kept & self.ends[i]).bit_count() % 2
                crossed |= flip << i
            result.append((crossed, kept, sign))
        return result


@cache
def contracted_terms(colour, marks, marked_hubs, unmarked_hubs):
    table = sum(b**unmarked_hubs * t for b, t in enumerate(form(colour, marks, marked_hubs)))
    return [(index, table[index]) for index in zip(*np.nonzero(table))]


def check(colour, multiplicities, hubs, extra=()):
    graph = Expanded(colour, multiplicities, hubs)
    lengths = []
    for i, (x, y) in enumerate(graph.links):
        unlike = (graph.colour >> x ^ graph.colour >> y) & 1
        shortest = 1 + 2*((x, y) in graph.links[:i]) if unlike else 2
        lengths.append(shortest + 2*(i in extra))
    adj, paths, _ = subdivision(graph, lengths)
    target = direct(graph, adj, paths)
    for s, expected in enumerate(target):
        marks = s & 7
        selected = (s & graph.all_sites & ~7).bit_count()
        terms = contracted_terms(colour, marks, population(selected), hubs-selected)
        data = [UNIT]*3
        for path, i in zip(paths, graph.bundles):
            row = signature(tuple(s >> j & 1 for j in path), colour >> path[0] & 1)
            data[i] = multiply(data[i], tuple(row)+(0,)*4)
        a, b, c = data
        value = sum(v*a[i]*b[j]*c[k] for (i, j, k), v in terms)
        assert value == 2*expected, (colour, multiplicities, hubs, lengths, s, value, expected)
    return len(target)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(f"Audited {audit_rules()} connected support types.", flush=True)
    count = coordinates = 0
    for multiplicities in product(range(1, 4), repeat=3):
        for h in range(5):
            if sum(multiplicities)+h <= 7:
                coordinates += check(0, multiplicities, h)
                count += 1
    for multiplicities in product(range(1, 4), repeat=3):
        a, b, c = multiplicities
        if 2*(a+b-2)+c <= 7:
            coordinates += check(1, multiplicities, 0)
            count += 1
    for case in ((0, (2, 2, 2), 3), (0, (3, 3, 3), 0), (0, (1, 1, 1), 6),
                 (0, (3, 1, 1), 2, (1,)), (1, (2, 2, 3), 0, (1,)),
                 (0, (1, 1, 1), 2, (0, 1)), (0, (0, 0, 0), 7)):
        coordinates += check(*case)
        count += 1
    print(f"Matched {coordinates:,} coordinates on {count} expanded graphs.")
