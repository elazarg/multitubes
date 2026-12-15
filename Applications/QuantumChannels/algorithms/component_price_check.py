"""Check the rooted component costs and the signed cycle preparations."""

from functools import cache
from math import prod

from reconnecting_paths_check import components, series
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def subsets(s):
    yield 0
    yield from _subsets(s)


class Costs:
    def __init__(self, graph, pattern):
        self.full = (1 << len(graph)) - 1
        odd, self.h, _ = _tables(graph)
        self.parts = {s: tuple(components(graph, s)) for s in range(self.full + 1)}
        self.closed = {s: s for s in self.parts}
        for s in self.parts:
            for b in _bits(s):
                self.closed[s] |= graph[b.bit_length() - 1]
        self.poly = {s: self.h[s] if pattern is None or not s & (odd[s] ^ pattern) else 0
                     for s in self.parts}
        self.c, self.g = series(self.poly)
        self.connected = [s for s in self.parts if len(self.parts[s]) == 1 and self.poly[s]]
        self.price = cache(self._price)

    def _price(self, mask, part):
        assert part & mask == part
        value = sum(self.poly[s] * self.c[mask ^ s ^ part]
                    for s in subsets(mask & ~self.closed[part]))
        assert value >= 0
        return value

    def check_root(self, mask, bit):
        terms = {s: self.price(mask, s) for s in self.connected
                 if bit & s and not s & ~mask}
        assert self.g[mask] == -sum(self.h[s] * p for s, p in terms.items())
        # All-minus evaluation with independent worst signs, directly in K.
        total = 0
        for s in subsets(mask):
            if self.poly[s]:
                root = next((x for x in self.parts[s] if x & bit), 0)
                total += self.poly[s] * self.c[mask ^ s] * (-self.h[root] if root else 1)
        assert total == self.g[mask] - sum(terms.values())

    def cycles(self, blocked):
        weights = {s: (0 if s.bit_count() == 1 else (-1) ** (s.bit_count() // 2 + 1))
                   if s & blocked else 1 for s in self.connected}

        def target(mask):
            return {s: self.c[mask ^ s] * prod(weights[t] for t in self.parts[s])
                    for s in subsets(mask) if self.poly[s]}

        @cache
        def build(mask):
            if not mask & blocked:
                return target(mask)
            bit = (mask & blocked) & -(mask & blocked)
            rest = mask ^ bit
            total = dict.fromkeys(target(mask), 0)
            for u in subsets(rest):
                v = rest ^ u
                balance = self.g[u | bit]
                for part in self.connected:
                    if part == bit or not part & bit or part & ~(u | bit):
                        continue
                    cost = self.price(u | bit, part)
                    balance -= cost
                    if self.closed[part] & v:
                        balance += cost
                        continue
                    if cost:
                        for s, a in build(v).items():
                            total[s] += cost * a
                            total[s | part] += cost * a * weights[part]
                assert balance >= 0
                if balance:
                    for s, a in build(v).items():
                        total[s] += balance * a
            assert total == target(mask)
            return total

        build(self.full)
        return build.cache_info().currsize


def examples():
    # The six-cycle with a seventh vertex joined to alternate vertices.
    sharp = Costs((88, 104, 112, 3, 5, 6, 7), 0)
    assert sharp.g[127] == 12 and sharp.price(127, 64) == 24
    assert sum(sharp.price(127, s) for s in sharp.connected if s & 64 and s != 64) == 12
    failure = Costs((112,) * 4 + (15,) * 3, 0)
    assert failure.g[127] == 40 and failure.price(127, 64) == 90
    value = sum(failure.poly[s] * failure.c[127 ^ s] *
                (1 if not s & 64 else -int(64 not in failure.parts[s]))
                for s in range(128))
    assert value == -10


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    examples()
    roots = tests = tables = 0
    for n in range(4, 9):
        for graph in blocks(n):
            if n <= 7:
                for pattern in [None, *range(1 << n)]:
                    costs = Costs(graph, pattern)
                    for bit in _bits(costs.full):
                        costs.check_root(costs.full, bit)
                        roots += 1
            if all(row.bit_count() <= 3 for row in graph):
                costs = Costs(graph, 0)
                for blocked in subsets(costs.full):
                    tables += costs.cycles(blocked)
                    tests += 1
    print(f"{roots} root tests, {tests} blocked sets, {tables} tables")
