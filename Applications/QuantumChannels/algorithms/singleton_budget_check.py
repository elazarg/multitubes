"""Check single first-set subtraction and the three bounds on subdivided stars."""

from fractions import Fraction
from itertools import product
from math import gcd

from first_layer_check import data, sign, subsets, transform
from squarefree import _bits, _tables


def check_graph(g, left):
    """Compare the cut formula with direct transposition of each singleton."""
    odd, h, inv = _tables(g)
    v = len(h)-1
    right = v ^ left
    first = data(g, left)
    full = [h[s]*inv[v ^ s] for s in range(v+1)]
    single = {j: transform(first[j]) for j in _bits(right)}
    # The derivative of the logarithm at j has a common full coefficient.
    weights = {}
    for j in _bits(right):
        n = g[j.bit_length()-1]
        a = {}
        for t in subsets(left):
            rest = v ^ j ^ t
            a[t] = sum(h[u]*sign(u & n)*inv[rest ^ u] for u in subsets(rest))
        if weights:
            assert a == weights
        weights = a
    counts = 0
    for cut in range((v+1)//2):
        signs = [sign(s & odd[s] & cut) for s in range(v+1)]
        q = transform([x*y for x, y in zip(full, signs)])
        for j in _bits(right):
            n = g[j.bit_length()-1]
            lost = n & (~cut if j & cut else cut)
            row = transform([x*y for x, y in zip(single[j], signs)])
            for label in range(v+1):
                x = label & left
                pos = sum(weights[t] << t.bit_count() for t in subsets(x))
                neg = sum((weights[t]*sign(t & n)) << t.bit_count()
                          for t in subsets(x ^ lost))
                expected = pos-sign(label & j)*neg
                assert 0 <= expected <= 2*q[label]
                assert row[label] == (v+1)*expected
            counts += 1
    return counts


def mask_prices(g, left):
    """Test R_T <= exp(-sum U) R_(T union U) for every pair T,U."""
    _, h, inv = _tables(g)
    v = len(h)-1
    ratios = {n: [sum(h[s]*sign(s & n)*inv[w ^ s] for s in subsets(w))
                  for w in range(v+1)] for n in subsets(left)}
    count = 0
    for n, r in ratios.items():
        for t in subsets(n):
            for w, x in enumerate(ratios[t]):
                assert x <= sum(sign(s)*r[w ^ s] for s in subsets(w & (n ^ t)))
                count += 1
    return count


def tree(k):
    """Reconstruct diagonal and complementary entries after the local transformations."""
    # Vertex order is i,j,u_1,v_1,...,u_k,v_k.
    u = sum(4 << (2*a) for a in range(k))
    v = u << 1
    g = (2, 1 | u) + sum(((2 | (8 << (2*a)), 4 << (2*a)) for a in range(k)), ())
    odd, h, inv = _tables(g)
    first = [x*y for x, y in zip(h, transform(data(g, u | 1)[2]))]
    assert first == [len(h)*4**k*(3 if s == 0 else int(s <= 3)) for s in range(len(h))]
    for scale, row in ((1, inv[::-1]), (len(h), first)):
        # Transpose v, undo all uv edges. For j=0 input, transpose j by
        # reversing all X labels of i,u in the term selecting j.
        diagonal, flip = [0]*len(h), [0]*len(h)
        for s, value in enumerate(row):
            value *= sign(odd[s] & s & v)
            if s & 2:
                flip[s ^ 2] = value*sign(s & (1 | u))
            else:
                diagonal[s] = value
        for x, (a, b) in enumerate(zip(transform(diagonal), transform(flip))):
            # Fourier bit 1 denotes the minus X word. Count plus sites.
            plus = ~x & (u | 1)
            p = (~x & v) >> 1
            width = p.bit_count()
            if scale == 1:
                d = 3**width << (plus & ~p).bit_count()
                c = int(not plus & ~p)
            else:
                d, c = 1+int(bool(plus & 1)), int(not plus & 1)
            assert (a, b) == (scale*(2*4**k)*d, scale*(2*4**k)*c)


def phases(k):
    """Check the two phase mixtures by cyclotomic sums and the diagonal budget."""
    for axes in (False, True):
        n = 2**k if axes else k+1
        cost = Fraction(n-1, n)
        for s in range(1 << k):
            if axes:
                moment = sum(sign(s & j) for j in range(1, n))
            else:
                # Sum of powers of all nonidentity n-th roots.
                moment = n*int(s.bit_count() % n == 0)-1
            assert Fraction(moment, n) == int(s == 0)-Fraction(1, n)
        for p in range(k+1):
            for active in range(k-p+1):
                value = 2**active*3**p
                assert value-Fraction(1, n)-cost*2**p == (
                    value-2**p+Fraction(2**p-1, n)) >= 0

def reconstruct(k):
    """Enumerate the surviving products and average exponents modulo the root order."""
    arms = (1 << k)-1
    for axes in (False, True):
        n = 2**k if axes else k+1
        order = 4 if axes else 4*n
        for p in subsets(arms):
            for plus in subsets(arms):
                for leaf in range(2):
                    # Scale by n. Only A=P contributes off diagonal.
                    powers = [0]*order
                    for j in range(1, n):
                        t = [order//4*int(bool(b & j)) if axes else 2*j
                             for b in _bits(arms)]
                        for leaf_phase in (0, order//4):
                            centre = -leaf_phase-sum(t[a] for a in range(k)
                                                     if not p >> a & 1)
                            phase = -centre+(2*leaf-1)*leaf_phase
                            phase += sum(t[a]*(1 if plus >> a & 1 else -1)
                                         for a in range(k) if not p >> a & 1)
                            powers[phase % order] += 1
                    expected = (1-leaf)*(n*int(not plus & ~p)-1)
                    powers[0] -= 2*expected
                    # Cancel opposite roots, then test complete regular polygons.
                    if axes or leaf:
                        assert powers[:order//2] == powers[order//2:]
                    else:
                        step = 4*gcd(n, (plus & ~p).bit_count())
                        if step == order:
                            assert not any(powers)
                        else:
                            assert all(powers[r::step] == [powers[r]]*(order//step)
                                       for r in range(step))

                    coherent = (n-1)*len(subsets(p))
                    extra = 0
                    # Expand the tensor product D, assigning each site I,J or H.
                    for labels in product(range(3), repeat=k):
                        if any((a == 1 and not p >> i & 1) or
                               (a == 2 and not (p | plus) >> i & 1)
                               for i, a in enumerate(labels)):
                            continue
                        if 2 in labels:
                            extra += n
                        elif 1 in labels:
                            extra += 1
                        if leaf:
                            extra += n-int(not any(labels))
                    d = 3**p.bit_count()*2**(plus & ~p).bit_count()
                    assert coherent+extra == (1+leaf)*(n*d-1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    graphs = spectra = comparisons = 0
    for n in range(2, 7):
        for m in range(1, n):
            left = (1 << m)-1
            for rows in product(range(1 << m), repeat=n-m):
                cols = tuple(sum(1 << (m+j) for j, r in enumerate(rows) if r & i)
                             for i in _bits(left))
                g = cols + rows
                spectra += check_graph(g, left)
                comparisons += mask_prices(g, left)
                graphs += 1
    print(graphs, 'graphs,', spectra, 'singleton spectra,', comparisons, 'mask comparisons')
    for k in range(1, 5):
        tree(k)
        reconstruct(k)
    for k in range(1, 10):
        phases(k)
    print('Arm tables through four arms, phase averages through nine')
