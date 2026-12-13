"""Finite integer proof for all bipartite subdivisions of three cycle-rank-three cores.

Run with Python 3 and NumPy. Bits of a colour mask correspond to the numbered
terminals. Bits of a link mask follow the listed order, least significant first.
See squarefree-rank3.md for the reduction from paths of arbitrary length.
"""

from functools import cache
from itertools import product
from math import factorial

import numpy as np


TRIANGLE = ((0, 1), (0, 1), (0, 2), (0, 2), (1, 2))
SQUARE = ((0, 1), (0, 1), (2, 3), (2, 3), (0, 2), (1, 3))
K4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
CASES = ((TRIANGLE, (0, 2, 6)), (SQUARE, (0, 1, 3, 5, 6)), (K4, (0, 2, 6)))


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            return
        part = (part - 1) & mask


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def partitions(sites):
    if not sites:
        yield ()
        return
    bit = sites & -sites
    for blocks in partitions(sites ^ bit):
        yield (bit,) + blocks
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block | bit,) + blocks[i + 1:]


def rays(x, y, a, b, direct):
    """Terminal colours x,y and membership a,b in S. Five incomplete and four complete entries."""
    rows = set()
    if not a and not b:
        if x != y and direct:
            rows.add((1, -1, 1, 1, 0, -1, 0, 0, 0))
        rows.add((4, 0, 4, 4, 1, -1, 0, 0, 0))
        rows.add((1, 0, 1, 1, 0, 0, 0, 0, 0))
        rows.add((1, 1, 1, 1, 1, 0, 0, 0, 0))
    if a and b:
        rows.add((0, 0, 0, 0, 0, 0, 1, 0, 0))

    def ends(marked):
        return [(1, 1)] if marked else [(1, 0), (1, 1)]

    # A partial path with completion suppressed, including mixed colours.
    for (p, q), (r, s) in product(ends(a), ends(b)):
        rows.add((p*r, p*r, q*r, p*s, q*s, 0, 0, 0, 0))
    for z in (0, 1):
        if (a and x != z) or (b and y != z):
            continue
        p, q = (1, 1) if a else (3, 1) if x == z else (1, 0)
        r, s = (1, 1) if b else (3, 1) if y == z else (1, 0)
        for sign in (1, -1):
            rows.add((p*r, p*r, q*r, p*s, q*s, 0, 0, sign*(1-z), sign*z))
    return np.array(sorted(rows), dtype=np.int64)


class Core:
    def __init__(self, links, colour):
        self.links = links
        self.colour = colour
        self.ends = [(1 << i) | (1 << j) for i, j in links]
        self.all_sites = (1 << (max(max(e) for e in links) + 1)) - 1

    @cache
    def components(self, links):
        """Pairs (connected link set, incident terminals), ignoring isolated sites."""
        if not links:
            return ()
        component = links & -links
        while True:
            sites = 0
            for i in bits(component):
                sites |= self.ends[i]
            larger = sum(1 << i for i in bits(links) if self.ends[i] & sites)
            if larger == component:
                return ((component, sites),) + self.components(links ^ component)
            component = larger

    def cuts(self, links, sites):
        for crossed in subsets(links):
            if not crossed:
                continue
            odd = 0
            for i in bits(crossed):
                odd ^= self.ends[i]
            if odd:
                continue
            for kept in subsets(sites):
                if all((self.ends[i] & (kept ^ (self.colour if crossed >> i & 1 else 0)))
                       .bit_count() % 2 == 0 for i in bits(links)):
                    yield crossed, kept

    @cache
    def rule(self, links, sites):
        """Triples (crossed links, retained terminals, multiplier in the inverse)."""
        rank = links.bit_count() - sites.bit_count() + 1
        if rank in (1, 3):
            crossed, kept = max(self.cuts(links, sites), key=lambda t: (t[0].bit_count(), -t[0]))
            return ((crossed, kept, 1), (crossed, kept ^ sites, 1))
        if rank == 2 and self.links == K4 and self.colour == 0:
            # The four-cycle leaves a single uncrossed chord.
            crossed = next(f for f, u in self.cuts(links, sites)
                           if f.bit_count() == 4 and u == sites)
            return ((crossed, sites, 1), (crossed, 0, -1))
        if rank == 2 and self.links != K4 and links & 15 == 15:
            # Both doubled sides, with their common vertex or connecting bridge.
            joint = 1 if links == 47 else 0
            return tuple((f, u, (-1)**(bool(f & 3) + bool(f & 12) + (u >> joint & 1)))
                         for f, u in self.cuts(links, sites))
        return ()

    def inverse(self, links, marks, types):
        """Normalized inverse coordinate g. Types 0,1,2,3 mean empty, full, colour 0, colour 1."""
        value = 1
        for component, sites in self.components(links):
            indices = bits(component)
            if all(types[i] == 0 for i in indices) or all(types[i] == 1 for i in indices):
                continue
            subtotal = 0
            for crossed, kept, multiplier in self.rule(component, sites):
                if marks & sites & ~kept:
                    continue
                remaining = 0
                for i in indices:
                    if crossed >> i & 1:
                        x = self.links[i][0]
                        retained_colour = 1 ^ ((kept ^ self.colour) >> x & 1)
                        if types[i] not in (0, 2 + retained_colour):
                            break
                    elif self.ends[i] & kept:
                        remaining |= 1 << i
                    elif types[i] != 0:
                        break
                else:
                    subtotal += multiplier * self.inverse(remaining, marks, types)
            value *= subtotal
        return value

    def form(self, marks, rows):
        """Coefficient array of the multilinear form in the nine entries per link."""
        result = np.zeros((9,) * len(self.links), dtype=np.int64)
        possible = [tuple(np.flatnonzero(row[:, 5:].any(axis=0))) for row in rows]
        free = self.all_sites ^ marks
        for added in subsets(free):
            present = marks | added
            eligible = sum(1 << i for i, ends in enumerate(self.ends) if not ends & ~present)
            for blocks in partitions(free ^ added):
                weight = (-1)**(len(blocks) + free.bit_count()) * factorial(len(blocks))
                incomplete = []
                for i, (x, y) in enumerate(self.links):
                    status = (present >> x & 1) + 2*(present >> y & 1)
                    same = any(b & self.ends[i] == self.ends[i] for b in blocks)
                    incomplete.append(status + 1 if status else int(same))
                for complete in subsets(eligible):
                    choices = [ts if complete >> i & 1 else (-1,) for i, ts in enumerate(possible)]
                    for types in product(*choices):
                        g = self.inverse(complete, marks, types)
                        index = tuple(5 + t if t >= 0 else k for k, t in zip(incomplete, types))
                        result[index] += weight * g
        return result

    def check(self):
        count = 0
        for m in subsets(self.all_sites):
            c = self.colour
            rows = [rays(c >> x & 1, c >> y & 1, m >> x & 1, m >> y & 1,
                         (x, y) not in self.links[:i]) for i, (x, y) in enumerate(self.links)]
            values = self.form(m, rows)
            # Each contraction takes the first free index and appends a ray index.
            # The sum of absolute terms stays below 16*15*24*5**6*6**3*9**6 < 2**63.
            for row in rows:
                values = np.tensordot(values, row, axes=(0, 1))
            if values.min() < 0:
                index = np.unravel_index(values.argmin(), values.shape)
                raise ValueError((self.links, c, m, [r[i] for r, i in zip(rows, index)]))
            count += values.size
        return count


if __name__ == "__main__":
    total = 0
    for links, colours in CASES:
        for colour in colours:
            count = Core(links, colour).check()
            print(links, colour, count, flush=True)
            total += count
    print(f"Verified {total:,} products of path signatures.")
