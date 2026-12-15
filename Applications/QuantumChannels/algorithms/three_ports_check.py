"""Check two three-site replacements by rational arithmetic on layer patterns.

Bits 0..3 form a square with parts 01 and 23. Bits 4..6 are a,b,c.
Bit 7, when present, is an auxiliary site adjacent to b,c.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

from price_replacement_check import graph, layers
from squarefree import _tables
from strict_layers_check import partitions


def square_edges(mask):
    return [(0, 2), (1, 2), (0, 3), (1, 3), (4, 0), (5, 2), (6, 3)] + (
        [(4, 1)] if mask == 3 else [])


def toggles(bits):
    return [(4, j) for j in (5, 6) if bits & (1 << (j-5))]


def column(g, generators):
    """Expand a signed basis and verify local commutation and the character."""
    word = {0: 1}
    for gen in generators:
        t = abs(gen)
        assert 0 < t < 1 << len(g) and t not in word
        word.update({s ^ t: v if gen > 0 else -v for s, v in word.items()})
    for s, t in product(word, repeat=2):
        assert word[s ^ t] == word[s]*word[t]
        for j, adj in enumerate(g):
            assert ((s >> j & 1)*(t & adj).bit_count()
                    - (t >> j & 1)*(s & adj).bit_count()) % 2 == 0
    return word


def read():
    groups = defaultdict(lambda: defaultdict(Counter))
    counts = Counter()
    for line in Path(__file__).with_name('three_ports.txt').read_text().splitlines():
        if line.startswith('#'):
            continue
        branch, bits, order, axis, weight, *basis = line.split()
        branch, bits, weight = int(branch), int(bits), Fraction(weight)
        assert branch in (1, 3) and bits in range(4) and weight > 0
        assert axis in ('-', 'X', 'Y', 'Z')
        arrows = () if order == '-' else tuple(
            tuple('abc'.index(x) for x in edge) for edge in order.split(','))
        proxy = axis != '-'
        edges = square_edges(branch)+toggles(bits)
        g = graph(7+int(proxy), edges+([(5, 7), (6, 7)] if proxy else []))
        table = groups[branch, bits, arrows, proxy][axis]
        for s, v in column(g, map(int, basis)).items():
            if proxy:
                letter = 'IZXY'[2*(s >> 7)+((s & 96).bit_count() % 2)]
                assert letter in ('I', axis)
            table[s] += weight*v
        counts[branch] += 1

    combined = defaultdict(list)
    for (branch, bits, arrows, proxy), rows in groups.items():
        if proxy:
            word = {}
            for s in range(256):
                letter = 'IZXY'[2*(s >> 7)+((s & 96).bit_count() % 2)]
                if letter == 'I':
                    assert rows['X'][s] == rows['Y'][s] == rows['Z'][s]
                    word[s] = rows['X'][s]
                else:
                    word[s] = rows[letter][s]
        else:
            word = rows['-']
        combined[branch].append((bits, arrows, proxy, word))
    return combined, counts


def target(mask, selected, blocks):
    """Independent division for the square, with one sign ratio per block."""
    g = graph(4, square_edges(mask)[:4])
    _, h, b = _tables(g)
    table = b.copy()
    for block in blocks:
        contacts = sum(1 << i for j, i in square_edges(mask)[4:] if block >> (j-4) & 1)
        signed = [v*(-1)**((contacts & t).bit_count()) for t, v in enumerate(h)]
        for factor in (signed, b):
            table = [sum(table[s ^ u]*factor[u] for u in range(16) if not u & ~s)
                     for s in range(16)]
    return table[15 ^ selected]


def check_patterns(branch, groups):
    count = 0
    different = 0
    for j in range(8):
        for blocks in partitions(7 ^ j):
            for selected in range(16):
                values = []
                for order in permutations(blocks):
                    layer = [next(k for k, s in enumerate((j, *order)) if s >> i & 1)
                             for i in range(3)]
                    value = 0
                    for bits, arrows, proxy, word in groups:
                        if any(layer[a] >= layer[d] for a, d in arrows):
                            continue
                        sign = (-1)**sum(layer[0] == layer[t-4] > 0 for _, t in toggles(bits))
                        s = selected+16*j
                        if proxy:
                            odd = sum((t & 6).bit_count() % 2 for t in blocks)
                            value += sign*((1+2*odd)*word[s]+word[s+128])
                        else:
                            value += sign*word[s]
                    values.append(value)
                assert sum(values) == len(values)*target(branch, selected, blocks)
                count += 1
                different += len(set(values)) > 1
    return count, different


def direct(branch, groups):
    """Also compare the entire operator on the actual templates by layer recursion."""
    # Add site 7 on the side of b,c and site 8 on the side of a.
    count = 0
    for edge in range(4):
        for mask in range(16):
            outside = toggles(edge)+[e for j, e in enumerate(((4, 7), (5, 8), (6, 8), (7, 8)))
                                      if mask >> j & 1]
            expected = _tables(graph(9, outside+square_edges(branch)))[2][::-1]
            a = [0]*512
            for bits, arrows, proxy, word in groups:
                ext = [(x-4, y-4) for x, y in outside+toggles(bits)]
                if proxy:
                    ext += [(1, 5), (2, 5)]
                # graph() uses OR, so cancel repeated edges first.
                g = graph(5+int(proxy), [e for e, n in Counter(ext).items() if n % 2])
                h = _tables(g)[1]
                ordered = [(1 << i, 1 << j) for i, j in arrows]
                for s, v in layers(h, len(h)-1, before=ordered).items():
                    if v:
                        for t in range(16):
                            key = t+16*(s & 7)+128*(s >> 5)
                            a[t+16*(s & 31)] += v*word[key]
            assert a == expected
            count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    all_groups, sizes = read()
    for case in (1, 3):
        items = all_groups[case]
        print(case, sizes[case], len(items), *check_patterns(case, items), direct(case, items))
