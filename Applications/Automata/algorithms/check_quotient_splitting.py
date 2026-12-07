"""Check sections and optimal conflict depths independently on small deterministic quotients."""

from itertools import product

from quotient_splitting import Conflict, rooted_section


def run(table, state, word):
    for letter in word:
        state = table[state, letter]
    return state


def check_instance(quotient, upper, projection, alphabet, seed, words):
    start = projection[seed]
    result = rooted_section(alphabet, start, seed, lambda q, a: quotient[q, a],
                            lambda b, a: upper[b, a], projection.__getitem__)
    runs = [(word, run(quotient, start, word), run(upper, seed, word)) for word in words]
    states = sorted({target for _, target, _ in runs})
    fibers = [[b for b, q in enumerate(projection) if q == state] for state in states]
    solutions = []
    for choices in product(*fibers):
        section = dict(zip(states, choices))
        if section[start] == seed and all(
            section[quotient[q, a]] == upper[section[q], a] for q in states for a in alphabet
        ):
            solutions.append(section)

    if isinstance(result, Conflict):
        assert not solutions
        for word, lift in [(result.access_word, result.access_lift),
                           (result.competing_word, result.competing_lift)]:
            assert run(quotient, start, word) == result.target
            assert run(upper, seed, word) == lift
        assert result.access_lift != result.competing_lift
        depth = max(len(result.access_word), len(result.competing_word))
        assert len(result.access_word) < len(states) and depth <= len(states)
        assert depth == min(max(len(u), len(v)) for u, q, s in runs for v, r, t in runs
                            if q == r and s != t)
        return True
    assert solutions == [result]
    return False


def check_tables(projection, alphabet):
    states = range(max(projection) + 1)
    q_edges = tuple(product(states, alphabet))
    upper_edges = tuple(product(range(len(projection)), alphabet))
    words = [word for d in range(len(states) + 1) for word in product(alphabet, repeat=d)]
    instances = conflicts = 0
    for targets in product(states, repeat=len(q_edges)):
        quotient = dict(zip(q_edges, targets))
        allowed = [[t for t, q in enumerate(projection) if q == quotient[projection[s], a]]
                   for s, a in upper_edges]
        for lifts in product(*allowed):
            upper = dict(zip(upper_edges, lifts))
            for seed in range(len(projection)):
                conflicts += check_instance(quotient, upper, projection, alphabet, seed, words)
                instances += 1
    return instances, conflicts


if __name__ == "__main__":
    totals = [check_tables(projection, tuple(range(size)))
              for projection in [(0, 0, 0), (0, 1, 1), (0, 0, 1, 1)] for size in range(3)]
    print(f"Checked {sum(n for n, _ in totals)} instances and "
          f"{sum(c for _, c in totals)} minimum-depth conflicts.")
