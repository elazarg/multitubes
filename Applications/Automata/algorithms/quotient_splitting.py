"""Find a rooted section on the reachable quotient, or two shortest-depth conflicting runs."""

from collections import deque
from collections.abc import Callable, Hashable, Iterable
from dataclasses import dataclass
from typing import Generic, TypeVar

Q = TypeVar("Q", bound=Hashable)
S = TypeVar("S")
A = TypeVar("A")


@dataclass(frozen=True)
class Conflict(Generic[Q, S, A]):
    """Two words reaching one quotient state and distinct upper states."""

    target: Q
    access_word: tuple[A, ...]
    competing_word: tuple[A, ...]
    access_lift: S
    competing_lift: S


def rooted_section(
    alphabet: Iterable[A],
    start: Q,
    seed: S,
    quotient_step: Callable[[Q, A], Q],
    upper_step: Callable[[S, A], S],
    project: Callable[[S], Q],
) -> dict[Q, S] | Conflict[Q, S, A]:
    """Search the accessible part of a finite quotient over a finite alphabet.

    The supplied projection must commute with letters. A mismatch on an examined
    transition raises ValueError. Upper states need equality but need not be hashable.
    """
    if project(seed) != start:
        raise ValueError("the seed must project to the quotient start")
    letters = tuple(alphabet)
    representatives = {start: seed}
    parents: dict[Q, tuple[Q, A]] = {}
    pending = deque([start])

    def access_word(state: Q) -> tuple[A, ...]:
        reversed_word = []
        while state != start:
            state, letter = parents[state]
            reversed_word.append(letter)
        return tuple(reversed(reversed_word))

    while pending:
        source = pending.popleft()
        for letter in letters:
            target = quotient_step(source, letter)
            lift = upper_step(representatives[source], letter)
            if project(lift) != target:
                raise ValueError("projection disagrees with an examined transition")
            if target not in representatives:
                representatives[target] = lift
                parents[target] = (source, letter)
                pending.append(target)
            elif representatives[target] != lift:
                return Conflict(target, access_word(target), access_word(source) + (letter,),
                                representatives[target], lift)
    return representatives


if __name__ == "__main__":
    # At the quotient root the two letters choose different lifts of the same state.
    print(rooted_section("ab", False, None, lambda q, _: not q,
                         lambda b, a: a if b is None else None, lambda b: b is not None))
