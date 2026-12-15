"""Generate the exact Pauli and three-axis semidefinite program in W coordinates.

Each Pauli column has one nonnegative weight. A triple block takes a scale,
four transverse coefficients and one chord. Its two matrices must be positive
semidefinite. Sum the sparse contributions and match every desired coefficient.
Use Fraction or integers in the verifier.
"""

from fractions import Fraction
from itertools import combinations, product

from squarefree import _bits


def neighbourhoods(graph):
    """Binary odd neighbourhoods of all selections."""
    odd = [0]
    for mask in range(1, 1 << len(graph)):
        bit = mask & -mask
        odd.append(odd[mask ^ bit] ^ graph[bit.bit_length()-1])
    return odd


def mismatch(a, b, odd):
    """Sites where the two Pauli strings anticommute."""
    return a & odd[b] ^ b & odd[a]


def matches(odd, fixed):
    """Stabilizers matching an axis choice on fixed sites."""
    for axes in product(range(3), repeat=fixed.bit_count()):
        x, y, z = (sum(i for i, a in zip(_bits(fixed), axes) if a == j)
                   for j in range(3))
        yield [s for s, b in enumerate(odd) if not (s & z or b & x or (s ^ b) & y)]


def characters(space):
    """All characters of a binary subspace as signed tables."""
    span = {0}
    words = [{0: 1}]
    for x in space:
        if x not in span:
            words = [w | {k ^ x: sign*v for k, v in w.items()} for w in words for sign in (1, -1)]
            span |= {k ^ x for k in span}
    return words


def pauli_columns(odd):
    """All maximal Pauli columns, allowing duplicates."""
    for space in matches(odd, len(odd)-1):
        yield from characters(space)


def triple_blocks(graph):
    """Yield (free sites, spectator character, four transverse labels)."""
    odd = neighbourhoods(graph)
    for triple in combinations(_bits(len(odd)-1), 3):
        free = sum(triple)
        for space in matches(odd, len(odd)-1-free):
            support = {s: (s | odd[s]) & free for s in space}
            if any(v.bit_count() == 1 for v in support.values()):
                continue
            aux = [s for s in space if not support[s]]
            reps = sorted({min(s ^ u for u in aux) for s in space if support[s] == free})
            a, b, c, _ = reps
            for word in characters(aux):
                yield free, word, (a, b, c, a ^ b ^ c)


def matrices(scale, coeff, chord):
    """The two order-three matrices in a block, linear in the variables."""
    a, b, c, d = coeff
    r = a+b+c+d, a+b-c-d, a-b+c-d, a-b-c+d
    return [((scale, x, chord), (x, scale, y), (chord, y, scale))
            for x, y in ((r[1], r[2]), (r[0], r[3]))]


def contribution(block, scale, coeff):
    """Sparse linear contribution of the block to the stabilizer table."""
    _, word, labels = block
    return {j ^ s: x*v for j, x in zip((0, *labels), (scale, *coeff), strict=True)
            for s, v in word.items()}


def positive(scale, coeff, chord):
    """Check every principal minor, including degenerate cases."""
    for matrix in matrices(scale, coeff, chord):
        (_, x, z), (_, _, y), _ = matrix
        if scale < max(abs(x), abs(y), abs(z)):
            return False
        if scale**3+2*x*y*z < scale*(x*x+y*y+z*z):
            return False
    return True


def transfer(x, y):
    """Supply x and -y on two flips of the same letter using y > x > 0."""
    if not y > x > 0:
        raise ValueError("a tilted step needs strict slack")
    price = Fraction(2*x*y, y-x)
    scale = y-x+2*price
    coeff = (x, -y, -price, -price)
    # r0=-scale forces the chord to equal -r3.
    return scale, coeff, -x-y


def weighted_transfer(x, y, d, e):
    """Cheapest tilted step with positive rational square roots d,e of unit costs."""
    if not y > x > 0 or min(d, e) <= 0:
        raise ValueError("need strict slack and positive square roots")
    total = Fraction((d+e)*x*y, y-x)
    p, q = total/d, total/e
    return y-x+p+q, (x, -y, -p, -q), -x-y-p+q


def moves(odd, i, s):
    """All local Pauli and tilted neighbours of s in the projection at bit i."""
    groups = {}
    for d in range(1, len(odd)):
        if d & i:
            continue
        m = mismatch(s, d, odd)
        if not m:
            yield s ^ d, (d,)
        elif m & i and m.bit_count() == 2:
            groups.setdefault(m, []).append(d)
    for a, b in combinations(groups, 2):
        for d in groups[a]:
            for e in groups[b]:
                if mismatch(d, e, odd) == a ^ b:
                    yield s ^ d ^ e, (d, e)


def route(graph, i, data):
    """Complete rational flip data at bit i, returning a list of charged steps.

    Each entry gives source, destination, intermediate labels (one for a
    Pauli step or two for a tilted step), input and output amounts. A sink
    alone has source zero and no intermediate labels. Return None exactly
    for infeasibility when deleting i leaves a connected graph.
    """
    odd = neighbourhoods(graph)
    if i <= 0 or i & (i-1) or i >= len(odd):
        raise ValueError("use a single vertex bit")
    remaining = len(odd)-1-i
    reached = remaining & -remaining
    while True:
        old = reached
        for b in _bits(old):
            reached |= graph[b.bit_length()-1] & remaining
        if reached == old:
            break
    if not graph[i.bit_length()-1] or reached != remaining:
        raise ValueError("the bit needs a neighbour and a connected deletion")
    if any(not s & i or not 0 <= s < len(odd) for s in data):
        raise ValueError("every prescribed label must flip the chosen bit")

    def pair(labels, strict):
        positive = {s: Fraction(data[s]) for s in labels if data.get(s, 0) > 0}
        negative = {s: -Fraction(data[s]) for s in labels if data.get(s, 0) < 0}
        p, n = sum(positive.values()), sum(negative.values())
        if p > n:
            return None
        if not p:
            return [(0, s, (), 0, y) for s, y in negative.items()]
        result = []
        for source, load in positive.items():
            seen = {source: None}
            queue = [source]
            for vertex in queue:
                for target, step in moves(odd, i, vertex):
                    if target in seen or (not strict and len(step) == 2):
                        continue
                    seen[target] = vertex, step
                    queue.append(target)
                if negative.keys() <= seen.keys():
                    break
            for target, demand in negative.items():
                path = []
                vertex = target
                while vertex != source:
                    prev, step = seen[vertex]
                    path.append((prev, vertex, step))
                    vertex = prev
                x, y = load*demand/n, load*demand/p
                length = len(path)
                for j, (u, v, step) in enumerate(reversed(path)):
                    def amount(k):
                        return length*x*y/((length-k)*y+k*x)
                    result.append((u, v, step, amount(j), amount(j+1)))
        return result

    result = []
    for letter in (0, i):
        pending = {s for s in range(len(odd)) if s & i and odd[s] & i == letter}
        total = sum(Fraction(data.get(s, 0)) for s in pending)
        if total > 0:
            return None
        if total < 0:
            result.extend(pair(pending, True))
            continue
        while pending:
            component = [pending.pop()]
            for s in component:
                for t in tuple(pending):
                    if not mismatch(s, t, odd):
                        pending.remove(t)
                        component.append(t)
            if sum(Fraction(data.get(s, 0)) for s in component):
                return None
            result.extend(pair(component, False))
    return result
