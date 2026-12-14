"""Check exact formal tensor coefficients by multiplying the series back by Z."""

from collections import Counter
from itertools import product
from math import prod

from substitution import coefficient, prepare


def expand(terms):
    result = Counter()
    for word, weight in terms.items():
        assert weight > 0
        factors = []
        for c in word:
            assert c in "bpxXdDyYrR"
            if c in "bp":
                factors.append([(c, 1)])
                continue
            axis = 'd' if c.lower() == 'r' else c.lower()
            factors.append([('p', 1), (axis, 1 if c.islower() else -1)])
            if c.lower() == 'r':
                factors[-1].append(('b', -1))
        for choice in product(*factors):
            result[''.join(x for x, v in choice)] += weight*prod(v for x, v in choice)
    return result


def check(n, edges, caps):
    adj = [0]*n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    polynomials = {}
    for q in product(*(range(c+1) for c in caps)):
        out = expand(coefficient(tuple(adj), q))
        polynomials[q] = out
        actual = out.copy()
        for s in product(*(range(min(a, 1)+1) for a in q)):
            if not any(s):
                continue
            sign = (-1)**(sum(s)+sum(s[i]*s[j] for i, j in edges))
            for word, value in polynomials[tuple(a-b for a, b in zip(q, s))].items():
                actual[word] += sign*value
        parity = [0]*n
        for i, j in edges:
            parity[i] ^= int(q[j] == 1)
            parity[j] ^= int(q[i] == 1)
        expected = Counter()
        if not any(a == 2 and b for a, b in zip(q, parity)):
            word = ''.join(['px', 'dy', 'b'][a][b] for a, b in zip(q, parity))
            e = sum(q[i] == q[j] == 1 for i, j in edges)
            odd = sum(b for a, b in zip(q, parity) if a == 1)
            expected[word] = (-1)**(q.count(2)+e+odd//2)
        assert actual == expected, (adj, q, actual-expected, expected-actual)
    return len(polynomials)


def physical_check():
    from fractions import Fraction as Q
    from random import Random
    from rank_one_check import expected, expand, graph

    trees = [('union', 0, 1), ('join', ('union', 2, 3), 4), 5, 6]
    core = [(0, 1), (1, 2), (2, 3), (3, 0)]
    pieces = list(map(graph, trees))
    edges = [edge for marks, inside in pieces for edge in inside]
    for i, j in core:
        edges.extend(product(pieces[i][0], pieces[j][0]))
    prefix = [Q(i+1, 100) for i in range(6)]

    def eigenvalue(t):
        levels = prefix+[t]
        return sum((-1)**(sum(s)+sum(s[i]*s[j] for i, j in edges))
                   * prod(v for b, v in zip(s, levels) if b)
                   for s in product((0, 1), repeat=7))

    a, b = eigenvalue(0), eigenvalue(1)
    assert a > 0 > b
    critical = a/(a-b)
    for t in [critical, critical/2]:
        circuit = prepare(prefix+[t], core, trees)
        assert expand(circuit) == expected(prefix+[t], edges)
        assert len(circuit.draw(Random(62).randrange)) == 7
    assert prepare(prefix+[(1+critical)/2], core, trees) is None


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    physical_check()
    total = 0
    for n in range(1, 5):
        for split in range(1, n//2+1) if n > 1 else [1]:
            pairs = list(product(range(split), range(split, n)))
            for bits in product(range(2), repeat=len(pairs)):
                total += check(n, [e for e, b in zip(pairs, bits) if b], [2]*n)
    total += check(5, list(product(range(2), range(2, 5))), [2, 2, 2, 1, 1])
    total += check(6, [(i, (i+1) % 6) for i in range(6)], [2, 2, 1, 1, 1, 1])
    print(f'{total} formal tensor coefficients verified.')
