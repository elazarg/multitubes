"""Check the forced triangles and the remedy using marks on both colours."""

from fractions import Fraction as Q

from independent_columns import IndependentColumns, subsets


def gadget():
    graph = [0]*8
    for j, neighbours in enumerate((7, 3, 3, 5, 6), start=3):
        for i in range(3):
            if neighbours >> i & 1:
                graph[j] |= 1 << i
                graph[i] |= 1 << j
    return graph


def check_local():
    f = IndependentColumns(gadget(), 7)
    base = 15
    triangles = {223, 239}
    counts = []
    for d in subsets(240):
        s = base | d
        assert f.sign[s] == (-1)**(1+d.bit_count())
        if f.sign[s] < 0:
            continue
        splits = set()
        for change in subsets(7 & ~f.odd[s]):
            if f.odd[change] & s:
                continue
            for x in subsets(s):
                y = s ^ x ^ change
                if not x & f.ordinary or not y & f.ordinary:
                    continue
                if x & f.odd[y] != y & f.odd[x]:
                    continue
                splits.add((change, min(x, y), max(x, y)))
                value = int(base in (x, y))-int(s in triangles)
                assert value >= 0
        assert splits
        if s in triangles:
            assert splits == {(0, base, d)}
        counts.append(len(splits))
    assert len(counts) == 8
    print("Unordered local splits", sum(counts))
    t = Q(4, 5)
    assert t*(1-2*t**3) == -Q(12, 625)


def exact_words(f):
    """Clear the denominator 5**10 * 2**1200 and evaluate by Walsh transforms."""
    data = [0]*(f.full+1)
    for s in range(f.full+1):
        m = (s & f.marked).bit_count()
        k = (s & f.ordinary).bit_count()
        numerator = 4**m * 5**(10-m) << (200*(6-k))
        for row, coeff in f.inverse(s).items():
            data[row] += numerator*coeff
    for a in subsets(f.ordinary):
        for i in range(16):
            bit = 1 << i
            if not bit & f.marked or bit & f.neighbours[a]:
                continue
            for b in subsets(f.marked ^ bit):
                j = a | b
                x, y = data[j], data[j | bit]
                data[j], data[j | bit] = x+y, x-y
    return data


def check_full():
    g = gadget()
    graph = g + [x << 8 for x in g]
    for i in range(3):
        graph[i] |= 1 << (8+i)
        graph[8+i] |= 1 << i
    high = 248 | (248 << 8)
    left = 7 | (248 << 8)
    full = (1 << 16)-1
    f = IndependentColumns(graph, high)
    assert not left & f.neighbours[left] and not (full ^ left) & f.neighbours[full ^ left]
    for i in range(16):
        available = full ^ (1 << i)
        reached = available & -available
        while True:
            more = reached | (available & f.neighbours[reached])
            if more == reached:
                break
            reached = more
        assert reached == available
    delta = Q(1, 2**200)
    assert (1+2*delta)**6-1 < Q(1, 9)**10
    assert 1+2**12*2**8+2**12 < 2**21
    assert 3*2**8*2**(21*7)*delta < Q(12, 625)
    words = exact_words(f)
    assert len(words) == 2**16
    assert min(words) > 0
    print("Strictly positive weights", len(words))


if __name__ == "__main__":
    check_local()
    check_full()
