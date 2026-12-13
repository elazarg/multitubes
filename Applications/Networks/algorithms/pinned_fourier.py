"""A necessary test on any Boolean pinned table or face of such a table."""


def complement_spectrum(counts: tuple[int, ...]) -> tuple[int, ...]:
    """Unnormalized Walsh transform of F(x)F(complement x), in binary mask order."""
    size = len(counts)
    if not size or size & (size - 1):
        raise ValueError("Expected a nonempty power-of-two table.")
    data = [a * b for a, b in zip(counts, reversed(counts), strict=True)]
    return _walsh(data)


def _walsh(data: list[int]) -> tuple[int, ...]:
    size = len(data)
    step = 1
    while step < size:
        for i in range(0, size, 2 * step):
            for j in range(i, i + step):
                a, b = data[j], data[j + step]
                data[j], data[j + step] = a + b, a - b
        step *= 2
    return tuple(data)


def passes_spectrum(counts: tuple[int, ...]) -> bool:
    """Check signs and exact Fourier support against the pairwise marginal determinants.

    A necessary test only. A face with a constant bit has zero complement spectrum.
    Use binary order, first port most significant. Cost O(k * 2^k) arithmetic operations.
    """
    if any(x < 0 for x in counts):
        return False
    spectrum = complement_spectrum(counts)
    if not counts[0] or not counts[-1]:
        return not any(spectrum)
    bits = [1 << i for i in range(len(counts).bit_length() - 1)]
    components = bits.copy()
    # The Walsh transform of the counts gives all two-bit marginal determinants
    # up to a common factor of four. Use a second butterfly pass via the same routine.
    moments = _walsh(list(counts))
    for i, a in enumerate(bits):
        for j, b in enumerate(bits[:i]):
            determinant = moments[0] * moments[a | b] - moments[a] * moments[b]
            if determinant < 0:
                return False
            if determinant:
                merged = components[i] | components[j]
                components = [merged if c & merged else c for c in components]
    groups = set(components)
    return all(value > 0 if all((x & c).bit_count() % 2 == 0 for c in groups) else value == 0
               for x, value in enumerate(spectrum))
