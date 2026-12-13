"""Exact support probabilities, Pauli constraints and density tests for parallel paths."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

import fused_rings
import parallel_sampler as sampler
import theta_dephasing


def check_weights(levels, sizes, edge):
    """Independently compare every prefix mass to sums of the triangular inverse."""
    solver = fused_rings if edge else theta_dephasing
    expected = solver.coefficients(levels, sizes)
    pages = fused_rings._pages(sizes, shared_edge=edge)
    n = len(levels)
    initial = sampler._initial(*levels[:2], (sizes[0] + 1) % 2, edge)
    sites = [(j, j == len(page), levels[v]) for page in pages for j, v in enumerate(page, 1)]
    suffix = sampler._suffix(initial, sites, edge)
    adj = [[] for _ in levels]
    for a, b in fused_rings._parallel_edges(pages, shared_edge=edge):
        adj[a].append(b)
        adj[b].append(a)
    assert sum(expected) == 1
    for x, y in product((False, True), repeat=2):
        prefix = {(x, y): {s: w for s, w in initial.items()
                           if (s.left == 1) == x and (s.right == 1) == y}}
        for k in range(n - 1):
            next_prefix = {}
            for bits, vector in prefix.items():
                mask = sum(b << i for i, b in enumerate(bits))
                actual = sum(w * suffix[k][s] for s, w in vector.items())
                assert actual == sum(expected[mask::1 << len(bits)]), (sizes, bits, actual)
                if k < len(sites):
                    for bit, choice in enumerate(sampler._advance(vector, sites[k])):
                        next_prefix[bits + (bool(bit),)] = choice
                else:
                    factors = []
                    for block, split in sampler._blocks(pages, adj, bits, edge):
                        members = set(block)
                        e = sum(w in members for v in block for w in adj[v]) // 2
                        sign = -(-1) ** (e + len(block)) if split else 1
                        factors.append((sum(1 << v for v in block), sign))
                    assert sorted(factors) == sorted(solver.product_factors(sizes, mask))
            prefix = next_prefix


def check_density(levels, sizes, edge):
    """Force every sequence of visible sampler bits and reconstruct the full density."""
    n = len(levels)
    dim = 1 << n
    dense = [[[Fraction(0), Fraction(0)] for _ in range(dim)] for _ in range(dim)]
    basis = tuple(product((0, 1), repeat=n))
    total = 0

    class Impossible(Exception):
        """This sequence of coin tosses has probability zero."""

    for bits in product((0, 1), repeat=2 * n):
        labels = iter(bits)
        weight = Fraction(1)

        def flip(p):
            nonlocal weight
            assert 0 <= p <= 1
            bit = next(labels)
            weight *= p if bit else 1 - p
            if not weight:
                raise Impossible
            return bool(bit)

        try:
            axes, signs = sampler.sample_product(levels, sizes, shared_edge=edge, flip=flip)
        except Impossible:
            continue
        assert next(labels, None) is None
        total += weight
        # Record each nonzero computational amplitude as a power of i.
        phase = {}
        for i, bits_for_i in enumerate(basis):
            if all(axis != "Z" or sign == (-1) ** b
                   for axis, sign, b in zip(axes, signs, bits_for_i)):
                phase[i] = sum((int(axis == "Y") + 2 * (sign == -1)) * b
                               for axis, sign, b in zip(axes, signs, bits_for_i))
        for i, a in phase.items():
            for j, b in phase.items():
                k = (a - b) % 4
                dense[i][j][k % 2] += (-1 if k >= 2 else 1) * weight / len(phase)
    assert total == 1
    edges = fused_rings.fused_edges(sizes) if edge else theta_dephasing.theta_edges(sizes)
    signs = [(-1) ** sum(bits[u] * bits[v] for u, v in edges) for bits in basis]
    for i, row in enumerate(basis):
        for j, col in enumerate(basis):
            attenuation = prod(t for t, a, b in zip(levels, row, col) if a != b)
            expected = Fraction(signs[i] * signs[j], dim) * attenuation
            assert dense[i][j] == [expected, 0], (sizes, row, col, dense[i][j], expected)


def main():
    """Exercise both core parities, exact zeros and long inputs."""
    rng = Random(4179)
    for edge, sizes in (
        (True, (2,)), (True, (2, 2, 2)), (True, (2, 4)),
        (False, (1, 1)), (False, (1, 1, 1, 1)), (False, (1, 3, 3)),
        (False, (2, 2, 2)), (False, (2, 4)),
    ):
        n = 2 + sum(sizes)
        for scale in (12, 80):
            check_weights(tuple(Fraction(rng.randrange(1, 12), scale) for _ in range(n)),
                          sizes, edge)
        check_weights((Fraction(1),) + (Fraction(0),) * (n - 1), sizes, edge)
    t = Fraction(1, 10)
    check_density((t, t, 2 * t, t), (2,), True)
    check_density((t, 2 * t, t, t), (1, 1), False)
    check_density((t, t, t, t, t), (1, 1, 1), False)
    check_density((1, 1, 0, 0), (1, 1), False)
    for sizes, edge in (((2,) * 40, True), ((1,) * 80, False), ((40, 40), False)):
        n = 2 + sum(sizes)
        levels = [Fraction(1, 200)] * n
        axes, signs = sampler.sample_product(
            levels, sizes, shared_edge=edge,
            flip=lambda p: rng.randrange(p.denominator) < p.numerator
        )
        assert len(axes) == len(signs) == n
    try:
        sampler.sample_product((1, 1, 1, 1), (2,), shared_edge=True)
    except ValueError:
        pass
    else:
        raise AssertionError("An entangled state must be rejected.")
    print("Verified 24 prefix tables, four exact density matrices and three 82-site samples.")


if __name__ == "__main__":
    main()
