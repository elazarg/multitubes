"""Test the Fourier obstruction and compare with all small naturally labelled orders."""

from itertools import combinations, product

from pinned_fourier import complement_spectrum, passes_spectrum


def faces(table: tuple[int, ...]):
    """Every restriction, including the original table and the constant faces."""
    n = len(table).bit_length() - 1
    for pattern in product((0, 1, None), repeat=n):
        yield tuple(value for x, value in enumerate(table)
                    if all(bit is None or x >> i & 1 == bit for i, bit in enumerate(pattern)))


def check() -> None:
    """Both examples are log-supermodular. Only the second needs strictness."""
    for layers in ((1, 1, 1, 2, 4), (1, 1, 1, 2, 5)):
        table = tuple(layers[x.bit_count()] for x in range(16))
        assert all(table[a] * table[b] <= table[a & b] * table[a | b]
                   for a, b in product(range(16), repeat=2))
        assert not passes_spectrum(table)
        assert complement_spectrum(table)[15] == 2 * layers[-1] - 10
        if layers[-1] == 5:
            assert all(min(complement_spectrum(f)) >= 0 for f in faces(table))
            assert all(passes_spectrum(f) for f in faces(table) if len(f) < 16)

    # Include comparable marks, marginalized bits and fixed bits.
    n = 5
    pairs = tuple(combinations(range(n), 2))
    tables = set()
    for relation in range(1 << len(pairs)):
        states = [x for x in range(1 << n)
                  if all(not (relation >> k & 1 and x >> i & 1) or x >> j & 1
                         for k, (i, j) in enumerate(pairs))]
        for marks in combinations(range(n), 4):
            counts = [0] * 16
            for x in states:
                counts[sum((x >> i & 1) << j for j, i in enumerate(marks))] += 1
            tables.add(tuple(counts))
    restrictions = {f for t in tables for f in faces(t)}
    for f in restrictions:
        assert passes_spectrum(f), f
        assert all(v == sum((-1) ** ((x & mask).bit_count()) * a * f[~x]
                            for x, a in enumerate(f))
                   for mask, v in enumerate(complement_spectrum(f)))
    print(f"Checked {len(tables):,} marked tables and {len(restrictions):,} distinct faces.")


if __name__ == "__main__":
    check()
