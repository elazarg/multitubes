"""Independently expand the circuits from rank_one.py in the full Pauli basis."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod
from random import Random

from cut_ppt import ppt
from rank_one import _compile, expression, prepare, sampler


def graph(t):
    if isinstance(t, int):
        return [t], []
    op, lhs, rhs = t
    a, e = graph(lhs)
    b, f = graph(rhs)
    if op == "union":
        return a+b, e+f
    return a, e+f+list(product(a, b))


def expand(root):
    """Pauli traces, with keys (X mask, Z mask) and (1,1) denoting Y."""
    @cache
    def visit(node):
        if node.op == "site":
            i, axis, sign = node.args
            assert node.weight >= 0 and abs(sign) == 1 and axis in ("X", "Y", "Z")
            return {(0, 0): node.weight,
                    ((axis != "Z") << i, (axis != "X") << i): node.weight*sign}
        out = {}
        if node.op == "sum":
            for c, x in node.args:
                assert c >= 0
                for k, v in visit(x).items():
                    out[k] = out.get(k, 0) + c*v
        else:
            assert node.op == "product"
            left, right = map(visit, node.args)
            for (x, z), p in left.items():
                for (a, b), q in right.items():
                    assert not ((x | z) & (a | b))
                    out[x | a, z | b] = p*q
        assert out[0, 0] == node.weight
        return {k: v for k, v in out.items() if v or k == (0, 0)}
    output = visit(root)
    visit.cache_clear()
    return output


def expected(levels, edges):
    out = {}
    for x in range(1 << len(levels)):
        z, sign = 0, 1
        for i, j in edges:
            if x >> i & 1:
                z ^= 1 << j
            if x >> j & 1:
                z ^= 1 << i
            if x >> i & x >> j & 1:
                sign *= -1
        sign *= (-1)**((x & z).bit_count()//2)
        out[x, z] = sign*prod(t for i, t in enumerate(levels) if x >> i & 1)*(1 << len(levels))
    return out


def check_message(levels, tree):
    """Recover A,D,TA,iDT directly from the graph-state Pauli expansion."""
    marks, edges = graph(tree)
    mask = sum(1 << i for i in marks)
    msg = _compile(levels, tree)
    p, gap = expand(msg.p), expand(msg.delta)
    targets = [{}, {}, {}]
    even = {}
    for (x, z), value in expected(levels, edges).items():
        odd = (x & mask).bit_count() % 2
        # Right multiplication by T sends X to -iY and Y to iX.
        phase = odd + (x & mask & z).bit_count() - (x & mask & ~z).bit_count()
        assert phase % 2 == 0
        targets[odd][x, z ^ mask] = (-1)**(phase//2 % 2)*value
        (targets[2] if odd else even)[x, z] = value
    def combine(a, b, scale):
        return {k: v for k in a.keys() | b.keys()
                if (v := a.get(k, 0)+scale*b.get(k, 0))}
    assert combine(p, gap, -msg.u) == even
    up = {k: msg.u*v for k, v in p.items()}
    r = combine(up, gap, -1)
    for bound, signal, pair in zip([p, up, r], targets, [msg.x, msg.y, msg.d]):
        for sign, node in zip((1, -1), pair):
            assert combine(bound, signal, sign) == {k: v for k, v in expand(node).items() if v}


def check(levels, tree, rng):
    edges = graph(tree)[1]
    recovered = expression(len(levels), edges)
    assert sorted(map(sorted, graph(recovered)[1])) == sorted(map(sorted, edges))
    state = prepare(levels, tree)
    assert (state is not None) == ppt(levels, edges)
    if state is None:
        return False
    check_message(levels, tree)
    assert expand(state) == expected(levels, edges), (tree, levels)
    assert set(state.draw(rng.randrange)) == set(range(len(levels)))
    return True


def trees(start, size):
    if size == 1:
        yield start
    for k in range(1, size):
        for a in trees(start, k):
            for b in trees(start+k, size-k):
                for op in ("union", "join"):
                    yield op, a, b


def singular(prefix, tree):
    edges = graph(tree)[1]
    def value(t):
        levels = prefix+[t]
        return sum((-1)**(x.bit_count()+sum((x >> i & x >> j & 1) for i, j in edges))
                   * prod(p for i, p in enumerate(levels) if x >> i & 1)
                   for x in range(1 << len(levels)))
    a, b = value(0), value(1)
    assert a > 0 >= b
    return prefix + [a/(a-b)]


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    rng = Random(416)
    ntrees = passed = 0
    for n in range(1, 6):
        for tree in trees(0, n):
            ntrees += 1
            levels = singular([Q(i+1, 50) for i in range(n-1)], tree)
            assert check(levels, tree, rng)
            passed += check([Q(rng.randint(1, 8), 8) for _ in range(n)], tree, rng)
    # Both inputs have nonzero delta, and both operations occur above them.
    def block(i):
        return "join", ("union", i, i+1), i+2
    for op in ("union", "join"):
        tree = ("join", (op, block(0), block(3)), block(6))
        assert check(singular([Q(i+1, 200) for i in range(8)], tree), tree, rng)
    cycle = [(i, (i+1) % 6) for i in range(6)]
    try:
        expression(6, cycle)
    except ValueError:
        pass
    else:
        raise AssertionError("Six-cycle accepted")
    for levels in [[0]*6, [0]+[Q(1, 10)]*5]:
        assert set(sampler(levels, cycle)(rng.randrange)) == set(range(6))
    assert sampler([1, 1], [(0, 1)]) is None
    path = [(i+a, i+2+b) for i in range(0, 1998, 2) for a, b in product(range(2), repeat=2)]
    draw = sampler([Q(1, 100)]*2000, path)
    assert len(draw(rng.randrange)) == 2000
    print(f"{ntrees+2} singular expansions, {ntrees} additional decisions ({passed} passing).")


if __name__ == "__main__":
    main()
