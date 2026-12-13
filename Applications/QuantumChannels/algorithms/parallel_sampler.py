"""Exact product-state sampling on parallel CZ paths with or without a shared edge."""

from collections.abc import Sequence
from fractions import Fraction
from itertools import product
from math import prod
from typing import NamedTuple

if __package__:
    from . import fused_rings, theta_dephasing
    from .complete_bipartite import Flip, _coin
else:
    import fused_rings
    import theta_dephasing
    from complete_bipartite import Flip, _coin


# A vertex label is 0 outside T, 1 in S, 2 in T minus S.
_BASE = -1
_COMPLETE = 3


class _State(NamedTuple):
    color: int  # Baseline, or the color of the selected core vertices.
    left: int
    right: int
    count: int = 0  # Complete paths so far, reduced to zero, odd or positive even.
    hit: bool = False  # Some core vertex belongs to S.
    previous: int = 0  # Label on the current path, or the complete-path sentinel.
    gap: bool = False  # Some vertex of this path lies outside T.


def _edge(a, b):
    if a + b == 3:
        return 0
    return -1 if a == b == 2 else 1


def _initial(x, y, right_color, shared_edge):
    """Signed weights before reading any internal vertices."""
    one = Fraction(1)
    out = {}
    for a, b in product(range(3), repeat=2):
        w = (one, x, -x)[a] * (one, y, -y)[b]
        if shared_edge:
            w *= _edge(a, b)
        if w:
            out[_State(_BASE, a, b)] = w
    if x and y:
        for a, b, color in product((1, 2), (1, 2), (0, 1)):
            if (a == 1 and color != 0) or (b == 1 and color != right_color):
                continue
            hit = a == 1 or b == 1
            out[_State(color, a, b, 0, hit)] = x * y * (-1) ** ((a == 1) + (b == 1))
    return out


def _steps(state, j, last, t):
    """Yield the visible bit, next state and signed multiplier on one site."""
    color, a, b, count, hit, previous, gap = state
    if previous != _COMPLETE:
        # Baseline or incomplete correction path. The same edge signs
        # include flips next to unselected core endpoints.
        for label, weight in enumerate((1, t, -t)):
            weight *= _edge(a if j == 1 else previous, label)
            missing = gap or label == 0
            if last:
                if color != _BASE and not missing:
                    continue
                weight *= _edge(label, b)
                target = _State(color, a, b, count, hit)
            else:
                target = _State(color, a, b, count, hit, label, missing)
            if weight:
                yield label == 1, target, weight
    if color != _BASE and t and (j == 1 or previous == _COMPLETE):
        # Complete correction path. All positions are in T.
        for selected in (False, True):
            if selected and j % 2 != color:
                continue
            if last:
                new_count = 2 if count == 1 else 1
                target = _State(color, a, b, new_count, hit or selected)
            else:
                target = _State(color, a, b, count, hit or selected, _COMPLETE)
            yield selected, target, -t if selected else t


def _suffix(initial, sites, shared_edge):
    """Contract signed suffixes, keeping only the reachable finite states."""
    layers = [set(initial)]
    for site in sites:
        layers.append({new for old in layers[-1] for _, new, _ in _steps(old, *site)})
    goal = 1 if shared_edge else 2
    suffix = [{} for _ in layers]
    suffix[-1] = {s: int(s.color == _BASE or (s.hit and s.count == goal)) for s in layers[-1]}
    for k in reversed(range(len(sites))):
        tail = suffix[k + 1]
        suffix[k] = {s: sum(weight * tail[new] for _, new, weight in _steps(s, *sites[k]))
                     for s in layers[k]}
    return suffix


def _advance(vector, site):
    choices = ({}, {})
    for state, mass in vector.items():
        for bit, new, weight in _steps(state, *site):
            target = choices[bit]
            target[new] = target.get(new, 0) + mass * weight
    return choices


def _draw_support(initial, sites, shared_edge, flip):
    suffix = _suffix(initial, sites, shared_edge)
    selected = []
    vector = initial
    for k in range(len(sites) + 2):
        if k < 2:
            choices = ({}, {})
            for state, w in vector.items():
                choices[state[k + 1] == 1][state] = w
            tail = suffix[0]
        else:
            choices = _advance(vector, sites[k - 2])
            tail = suffix[k - 1]
        off, on = (sum(w * tail[s] for s, w in option.items()) for option in choices)
        # Only the contracted visible prefix masses are probabilities.
        assert min(off, on) >= 0 and off + on > 0
        bit = flip(Fraction(on, off + on))
        selected.append(bit)
        vector = choices[bit]
    return selected


def _blocks(pages, adj, selected, shared_edge):
    """Produce just the blocks of the sampled support, with a split flag."""
    seen = [False] * len(adj)
    for start in range(len(adj)):
        if not selected[start] or seen[start]:
            continue
        component = [start]
        seen[start] = True
        for v in component:
            for w in adj[v]:
                if selected[w] and not seen[w]:
                    seen[w] = True
                    component.append(w)
        if start != 0 or 1 not in component:
            yield component, False
            continue
        complete = [all(selected[v] for v in page) for page in pages]
        count = sum(complete)
        if not count or count % 2 != shared_edge:
            yield component, False
            continue
        # Core vertices are colored by position. Tails stay with their endpoints.
        side = [0] * len(adj)
        side[1] = (len(pages[0]) + 1) % 2
        for page, full in zip(pages, complete):
            if full:
                for j, v in enumerate(page, 1):
                    side[v] = j % 2
            else:
                for v in reversed(page):
                    if not selected[v]:
                        break
                    side[v] = side[1]
        for color in (0, 1):
            yield [v for v in component if side[v] == color], True


def _product_state(pages, selected, shared_edge, flip):
    adj = [[] for _ in selected]
    for v, w in fused_rings._parallel_edges(pages, shared_edge=shared_edge):
        adj[v].append(w)
        adj[w].append(v)
    axes = ["Z"] * len(adj)
    signs = [1 if flip(Fraction(1, 2)) else -1 for _ in adj]
    inside = [False] * len(adj)
    odd = [False] * len(adj)
    for block, split in _blocks(pages, adj, selected, shared_edge):
        for v in block:
            inside[v] = True
        doubled_edges = 0
        touched = []
        for v in block:
            for w in adj[v]:
                doubled_edges += inside[w]
                odd[w] = not odd[w]
                touched.append(w)
        edges = doubled_edges // 2
        phase = (-1) ** (edges + sum(odd[v] for v in block) // 2)
        target = phase * (-(-1) ** (len(block) + edges) if split else 1)
        for v in block:
            axes[v] = "Y" if odd[v] else "X"
        current = prod(signs[v] for v in block)
        for w in touched:
            if odd[w] and not inside[w]:
                assert not selected[w]
                current *= signs[w]
            odd[w] = False
        # A vertex of this block appears in no other sign constraint.
        signs[block[0]] *= target * current
        for v in block:
            inside[v] = False
    return "".join(axes), tuple(signs)


def sample_product(
    coherences: Sequence[Fraction | int], page_sizes: Sequence[int], *,
    shared_edge: bool, flip: Flip = _coin
) -> tuple[str, tuple[int, ...]]:
    """Draw a product of Pauli eigenstates for a fully separable parallel-path state.

    List terminal coherences first, then each path's internal coherences in
    order. The sizes count only internal sites. Set shared_edge=True for a
    direct edge between terminals. The callback flip(p) supplies independent
    tosses of exact probability p. Return axes and signs in vertex order.
    """
    pages = fused_rings._pages(page_sizes, shared_edge=shared_edge)
    levels = tuple(map(Fraction, coherences))
    if len(levels) != pages[-1].stop:
        raise ValueError("Supply one coherence per vertex.")
    x, y = levels[:2]
    if not (0 <= x <= 1 and 0 <= y <= 1):
        raise ValueError("Coherences must lie in [0, 1].")
    solver = fused_rings if shared_edge else theta_dephasing
    profile = solver.profile([levels[page.start:page.stop] for page in pages])
    if profile is None or not profile.accepts(x, y):
        raise ValueError("The state is entangled.")
    initial = _initial(x, y, (len(pages[0]) + 1) % 2, shared_edge)
    sites = [(j, j == len(page), levels[v]) for page in pages for j, v in enumerate(page, 1)]
    selected = _draw_support(initial, sites, shared_edge, flip)
    return _product_state(pages, selected, shared_edge, flip)
