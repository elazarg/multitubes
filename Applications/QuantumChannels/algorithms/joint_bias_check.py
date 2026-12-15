"""Check the joint bias support rule and counting construction with integers."""

from itertools import product

from reconnecting_paths_check import components, series
from spectral_difference_check import transform
from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks, connected


def check(graph):
    odd, h, _ = _tables(graph)
    full = len(h)-1
    even = [v if not s & odd[s] else 0 for s, v in enumerate(h)]
    c, _ = series(dict(enumerate(even)))
    r = [v*c[full ^ s] for s, v in enumerate(even)]
    spectrum = transform(r.copy(), full)
    tests = zeros = single = 0
    for s in _subsets(full):
        if not even[s]:
            continue
        u = full ^ s
        constraints = [p for p in components(graph, u) if not p & odd[s]]
        shifts = {odd[d] & u for d in (0, *_subsets(s))}
        for x in (0, *_subsets(u)):
            # Sum the actual eigenvalues with the sign of K_s.
            m = sum((-1)**(s ^ y).bit_count()*spectrum[x | y]
                    for y in (0, *_subsets(s)))
            feasible = any(all((x ^ shift) & p for p in constraints) for shift in shifts)
            assert m >= 0 and (m > 0) == feasible
            tests += 1
            zeros += m == 0
            if s.bit_count() == 1:
                d = graph[s.bit_length()-1].bit_count()
                den = spectrum[x]+spectrum[x | s]
                a = min(d, x.bit_count())
                assert m <= den <= 3**a*m
                single += 1
    return tests, zeros, single


def marginals(graph, centre=None):
    odd, h, _ = _tables(graph)
    full = len(h)-1
    even = [v if not s & odd[s] else 0 for s, v in enumerate(h)]
    c, _ = series(dict(enumerate(even)))
    spectrum = transform([v*c[full ^ s] for s, v in enumerate(even)], full)
    count = 0
    for v in _bits(full if centre is None else centre):
        n = graph[v.bit_length()-1]
        d = n.bit_count()
        u = full ^ v
        for unseen in (0, *_subsets(u)):
            visible = u ^ unseen
            h = (visible & n).bit_count()
            for x in (0, *_subsets(visible)):
                q = min(h, x.bit_count())
                bound = 3**q * 2**min(unseen.bit_count(), d-q)
                pos = neg = 0
                for y in (0, *_subsets(unseen)):
                    pos += spectrum[x | y | v]
                    neg += spectrum[x | y]
                assert pos-neg <= pos+neg <= bound*(pos-neg)
                if centre is not None:
                    assert pos+neg == bound*(pos-neg)
                count += 1
    return count


def clause_graph(triples, output, reference):
    """Use separate occurrences, enforcing equal values by alternating cycles."""
    graph = []
    ports = {}
    selected = 0

    def vertex(*neighbours):
        i = len(graph)
        graph.append(0)
        for j in neighbours:
            graph[i] |= 1 << j
            graph[j] |= 1 << i
        return i

    def port(name):
        nonlocal selected
        i = vertex()
        ports.setdefault(name, []).append(i)
        selected |= 1 << i
        return i

    for a, b, c in triples:
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            vertex(vertex(port(i), port(j)), vertex(port(i), port(k)))
    for _ in range(2):
        vertex(port(reference), port(output))
    for group in ports.values():
        for a, b in zip(group, group[1:]+group[:1], strict=True):
            extra = vertex()
            selected |= 1 << extra
            vertex(a, extra)
            vertex(extra, b)
    return graph, selected, ports


def count(graph, selected, ports):
    """Contract the equality cycles. Use local spectra from direct convolution."""
    full = (1 << len(graph))-1
    assert all(2 <= n.bit_count() <= 3 for n in graph)
    assert all(connected(graph, full ^ i) for i in _bits(full))
    assert not any(n & selected for i, n in enumerate(graph) if (selected >> i) & 1)
    factors = []
    for part in components(graph, full ^ selected):
        masks = list(_bits(part))
        adj = [graph[b.bit_length()-1] for b in masks]
        assert all((n & selected).bit_count() % 2 == 0 for n in adj)
        assert len(adj) in (1, 3)
        local = tuple(sum(1 << j for j, b in enumerate(masks) if b & n) for n in adj)
        odd, h, _ = _tables(local)
        e = [v if not s & odd[s] else 0 for s, v in enumerate(h)]
        c, _ = series(dict(enumerate(e)))
        spec = transform([v*c[len(h)-1-s] for s, v in enumerate(e)], len(h)-1)
        factors.append((adj, spec))
    total = 0
    for bits in product((0, 1), repeat=len(ports)):
        # The intervening sites carry the opposite value to their ports.
        d = 0
        for group, bit in zip(ports.values(), bits, strict=True):
            for i in group:
                if bit:
                    d |= 1 << i
                else:
                    for b in _bits(graph[i]):
                        n = graph[b.bit_length()-1]
                        if not n & ~selected:
                            d |= n ^ (1 << i)
        value = 1
        for adj, spec in factors:
            word = sum(((n & d).bit_count() % 2) << j for j, n in enumerate(adj))
            value *= spec[word]
        total += value
    assert total % (1 << selected.bit_count()) == 0
    return total >> selected.bit_count()


def circuits():
    # Input names 1,2,3. Zero is the reference and 4,5 are gate outputs.
    for a, b, c, d in product(range(1, 4), range(1, 4), range(1, 5), range(1, 5)):
        if 4 not in (c, d) or not {1, 2, 3} <= {a, b, c, d}:
            continue
        clauses = []
        for i, j, z in ((a, b, 4), (c, d, 5)):
            clauses.extend([(i, z, 0), (j, z, 0), (i, j, z)])
        sat = 0
        for args in product((0, 1), repeat=3):
            v = [0, *args]
            v.append(1-v[a]*v[b])
            sat += 1-v[c]*v[d]
        yield clauses, 5, sat
    # Force a NAND of x and its negation, then negate. No accepting input.
    yield [
        (p, q, r) for i, j, z in ((1, 1, 2), (1, 2, 3), (3, 3, 4))
        for p, q, r in ((i, z, 0), (j, z, 0), (i, j, z))], 4, 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Marginals", sum(marginals(g) for n in range(4, 9) for g in blocks(n)))
    print("Stars", sum(marginals(((2 << d)-2,) + (1,)*d, 1) for d in range(10)))
    for size in range(4, 11):
        print(size, *map(sum, zip(*(check(g) for g in blocks(size)))), flush=True)
    for number, (triples, out, solutions) in enumerate(circuits(), 1):
        instance = clause_graph(triples, out, 0)
        assert count(*instance) == 8*32**len(triples)*solutions
    print("Circuits", number)
