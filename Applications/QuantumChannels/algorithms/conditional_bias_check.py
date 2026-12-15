"""Check conditional stabilizer bounds under every transpose and cycle sums."""

from squarefree import _bits, _subsets, _tables
from squarefree_check import blocks


def check(graph):
    odd, h, b = _tables(graph)
    full = len(h)-1
    e = [sign if not s & odd[s] else 0 for s, sign in enumerate(h)]
    c = [1]
    for s in range(1, full+1):
        c.append(-sum(e[t]*c[s ^ t] for t in _subsets(s)))
    count = mixtures = 0
    for i in _bits(full):
        n = graph[i.bit_length()-1]
        degree = n.bit_count()
        remote = full ^ i ^ n
        # All remote stabilizers at once imply every marginal by averaging.
        cuts = {tuple(((t & odd[t] & d).bit_count() % 2) for t in _subsets(remote))
                for d in (0, *_subsets(remote))}
        words = [0, *_subsets(remote)]
        for k, coef, phases in ((2, b, cuts), (1, c, [None])):
            signed = h if k == 2 else e
            for outside in words:
                den = num = 0
                for t in (0, *_subsets(outside)):
                    r = signed[t]
                    den += r*coef[n ^ outside ^ i ^ t]
                    num += r*coef[n ^ outside ^ t]
                assert 0 <= (1+k*degree)*num <= den <= (1+k)**degree*num
                mixtures += 1
            for phase in phases:
                signs = [1, *((-1)**p for p in phase)] if phase is not None else [
                    int(not t & odd[t]) for t in words]
                for x in words:
                    den = num = 0
                    for t, z in zip(words, signs, strict=True):
                        r = z*(-1)**(x & t).bit_count()
                        den += r*coef[full ^ t]
                        num += r*coef[full ^ t ^ i]
                    assert 0 <= (1+k*degree)*num <= den <= (1+k)**degree*num
                    count += 1
    return count, mixtures


def cycle(n):
    graph = tuple((1 << ((i-1) % n)) | (1 << ((i+1) % n)) for i in range(n))
    full = (1 << n)-1
    edge = [False]
    c = [1]
    for s in range(1, full+1):
        i = s & -s
        edge.append(edge[s ^ i] or bool(s & graph[i.bit_length()-1]))
        c.append(-sum((-1)**t.bit_count()*c[s ^ t]
                      for t in _subsets(s) if not edge[t] or t == full))
    assert c[full] == (1 << n)-3
    count = 0
    for s in _subsets(full):
        if edge[s]:
            continue
        free = full ^ s
        for i in _bits(s):
            free &= ~graph[i.bit_length()-1]
        value = sum((-1)**t.bit_count()*c[full ^ s ^ t]
                    for t in (0, *_subsets(free)) if not edge[t])
        assert value > 0 and c[full ^ s] == 1 << (n-2*s.bit_count())
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for n in range(4, 9):
        print(n, *map(sum, zip(*(check(g) for g in blocks(n)))), flush=True)
    print("Independent supports", sum(cycle(n) for n in range(4, 15, 2)))
