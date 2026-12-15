"""Verify the local tables for arbitrarily many parallel branches, using integers."""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial, prod

from split_obstruction_check import ODD, SIGN, PARTS
from squarefree import _subsets

# Each row is six times (a, e, d). Permute only the star positions.
ROWS = {
    (0, 1): {'p': (6, 6, 6), 'q': (0, 6, 6)},
    (1, 1): {'pp': (12, 12, 12), 'pq': (0, 12, 12), 'qp': (12, 12, 12),
             'qq': (0, 12, 12), 'rq': (0, 6, 6), 'sp': (6, 6, 6)},
    (2, 0): {'pp': (24, 24, 18), 'pq': (33, 33, 3), 'ps': (15, 15, 15),
             'qq': (6, 24, 18), 'qr': (9, 15, 6), 'rs': (3, 3, 0)},
    (3, 0): {'ppp': (48, 48, 42), 'ppq': (55, 55, 0), 'pps': (29, 29, 18),
             'pqq': (55, 55, 38), 'pqr': (5, 23, 18), 'pqs': (23, 23, 18),
             'prs': (3, 3, 0), 'pss': (9, 9, 6), 'qqq': (6, 48, 42),
             'qqr': (11, 29, 18), 'qrr': (3, 9, 6), 'qrs': (3, 3, 0),
             'rrs': (1, 1, 0), 'rss': (1, 1, 0)}
}
LETTERS = {'p': (1, 1, 0), 'q': (1, -1, 0), 'r': (0, -1, 1), 's': (0, 1, 1)}
ABS = {'p': (1, 1, 0, 0, 0), 'q': (1, -1, 0, 0, 0),
       'r': (1, 0, 0, 0, -1), 's': (1, 0, 0, 0, 1)}
FLIP = str.maketrans('pqrs', 'qpsr')
M = (21, 4, 8, 8, 3)
N = (13, 4, 4, 4, 1)


def basis(row):
    """Twice the coordinates on 1±X, then (1+U)(1+V), (1+U)(1-V), (1-U)(1+V)."""
    a, b, c, d, e = row
    return a-c-d+e+b, a-c-d+e-b, c+d, c-e, d-e


def local(n, m):
    def row(word):
        key = ''.join(sorted(word[:n])) + word[n:]
        return ROWS[n, m].get(key, (0, 0, 0))

    data = {}
    for letters in product(*(['pqrs']*n + ['pq']*m)):
        word = ''.join(letters)
        a, e, d = row(word)
        b = row(word.translate(FLIP))[0]
        assert 0 <= min(a, b) <= max(a, b) <= e and abs(a-b) <= d <= e
        data[word] = a, e, d
    for j in product(*([range(3)]*n + [range(2)]*m)):
        target = prod((4, 1, 1)[i] for i in j[:n])
        assert sum(a*prod(LETTERS[l][i] for l, i in zip(w, j))
                   for w, (a, _, _) in data.items()) == 6*target
    count = 0
    for j in product(*([range(5)]*n + [range(2)]*m)):
        def tensor(t, y):
            return prod(basis(t)[i] for i in j[:n])*prod(y[i] for i in j[n:])

        high = 6*tensor(M, (4, 2))
        low = 6*tensor(N, (2, 0))
        for w, (_, e, d) in data.items():
            f = prod(basis(ABS[l])[i] if k < n else 2*int(l == 'pq'[i])
                     for k, (l, i) in enumerate(zip(w, j)))
            high -= e*f
            low -= (e-d)*f
        assert high >= low >= 0
        count += 1
    return count


@cache
def splits(s):
    return [(x, s ^ x) for x in _subsets(s) if x < s ^ x
            and not (x & ODD[s ^ x] or (s ^ x) & ODD[x])]


def original_class():
    """Traverse the class from the one-part partition and sum the signed terms."""
    todo = [frozenset([2047])]
    seen = set(todo)
    t = Counter()
    while todo:
        p = todo.pop()
        coefficient = factorial(len(p)-1)*prod(-SIGN[s] for s in p)
        t[0] += len(p)*coefficient
        for s in p:
            t[s] -= SIGN[s]*coefficient
        adjacent = [p-{s} | {x, y} for s in p for x, y in splits(s)]
        adjacent.extend(p-{x, y} | {x+y} for x, y in combinations(p, 2)
                        if not (x & ODD[y] or y & ODD[x]))
        for q in adjacent:
            if q not in seen:
                todo.append(q)
                seen.add(q)
    assert len(seen) == 325
    finest = {p for p in seen if not any(splits(s) for s in p)}
    third = frozenset([67, 20, 40, 128, 256, 512, 1024])
    assert finest == set(map(frozenset, PARTS)) | {third}
    return t


def check_axes():
    """Both parities in each pair of letters on two stars and one link."""
    for word in product('pqrs', 'pqrs', 'pq'):
        axes = [None]*11
        for t in (0, 3):
            for flips in product((0, 1), repeat=3):
                mask = t + 64*flips[2]
                for i, (edge, pair) in enumerate(((20, 384), (40, 1536))):
                    if word[i] in 'pq':
                        mask |= flips[i]*edge
                    else:
                        mask |= (edge if t else 0) | (pair if flips[i] else 0)
                if ODD[mask] & 3 != t:
                    continue
                for i in range(11):
                    axis = ((mask >> i) & 1, (ODD[mask] >> i) & 1)
                    if any(axis):
                        assert axes[i] in (None, axis)
                        axes[i] = axis


def check_example():
    t = original_class()
    t = Counter({s: 2*v for s, v in t.items()})
    for sign in (-1, 1):
        for inside in (False, True):
            branch = (4, sign, 0, 0, 1) if inside else (M if sign == -1 else N)
            link = (1, sign) if inside else (2-sign, 1)
            for i, j, k in product(range(5), range(5), range(2)):
                mask = ((0, 20, 128, 256, 404 if inside else 384)[i]
                        + (0, 40, 512, 1024, 1576 if inside else 1536)[j]
                        + 64*k + 3*inside)
                t[mask] -= (sign if inside else -sign)*branch[i]*branch[j]*link[k]
    assert not any(t.values())


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for size in ROWS:
        print(size, local(*size), 'diagonal coordinates')
    check_axes()
    check_example()
    print('325 partitions, three finest, all coefficients agree')
