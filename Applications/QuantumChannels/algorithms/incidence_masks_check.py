"""Check the binary classification and the masks used in incidence reduction."""

from collections import Counter
from itertools import combinations_with_replacement, product


def words(rank, columns):
    return tuple(sum(((row & c).bit_count() % 2) << i
                     for i, c in enumerate(columns)) for row in range(1 << rank))


def private(a, d):
    return min((a & ~d).bit_count(), (d & ~a).bit_count())


def classified(rank, columns):
    if rank < 2:
        return True
    counts = Counter(columns)
    if rank == 2:
        return sum(n > 1 for n in counts.values()) <= 1
    if rank == 3:
        return len(columns) == 3 or (len(columns) == 4 and columns[-1].bit_count() == 2)
    return False


def check():
    matrices = good = masks = 0
    for rank in range(1, 5):
        basis = tuple(1 << i for i in range(rank))
        for size in range(rank, 9):
            for extra in combinations_with_replacement(range(1, 1 << rank), size - rank):
                columns = basis + extra
                space = words(rank, columns)
                bound = max(private(a, d) for a, d in product(space, repeat=2))
                assert (bound == 0) == (rank == 1)
                assert (bound <= 1) == classified(rank, columns)
                matrices += 1
                if bound > 1:
                    continue
                good += 1
                # Keep the pre-merge space even after restricting coordinates.
                for keep in range(1 << size):
                    projected = {x & keep for x in space}
                    for r, s, j in product(projected, repeat=3):
                        merged = r ^ s
                        assert merged in projected and j ^ r in projected
                        for t in (r, j, j ^ r):
                            partner = merged ^ t
                            assert partner in projected and private(t, partner) <= bound
                        masks += 1
    print(matrices, "systematic matrices,", good, "accepted,", masks, "projected triples")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    check()
