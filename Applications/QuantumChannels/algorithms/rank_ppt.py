"""Exact PPT on bipartite CZ graphs using a supplied binary rank decomposition."""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from fractions import Fraction

if __package__:
    from .graph_ppt import ppt as _bucket_ppt
else:
    from graph_ppt import ppt as _bucket_ppt


Tree = int | tuple["Tree", "Tree"]
_Table = dict[int, tuple[Fraction, int]]


@dataclass(slots=True)
class _Node:
    mask: int
    children: tuple["_Node", "_Node"] | None = None
    table: _Table = field(default_factory=dict)


def _balanced_tree(n: int) -> Tree:
    nodes: list[Tree] = list(range(n))
    while len(nodes) > 1:
        paired: list[Tree] = list(zip(nodes[::2], nodes[1::2]))
        if len(nodes) % 2:
            paired.append(nodes[-1])
        nodes = paired
    return nodes[0]


def _restricted_trees(tree: Tree, components: Sequence[int]) -> list[_Node]:
    """Validate leaves and suppress nodes with only one child in a component."""
    seen = set()
    stack: list[dict[int, _Node]] = []
    pending = [(tree, False)]
    while pending:
        branch, visited = pending.pop()
        if type(branch) is int:
            if not 0 <= branch < len(components) or branch in seen:
                raise ValueError("Tree leaves must list each vertex once.")
            seen.add(branch)
            component = components[branch]
            stack.append({component: _Node(1 << branch)} if component >= 0 else {})
        elif not isinstance(branch, tuple) or len(branch) != 2:
            raise ValueError("Each internal tree node must be a pair.")
        elif not visited:
            pending.extend(((branch, True), (branch[1], False), (branch[0], False)))
        else:
            right, left = stack.pop(), stack.pop()
            # Merge only the smaller dictionary's entries. Preserve the
            # original child order also when the right dictionary is larger.
            large, small = (left, right) if len(left) >= len(right) else (right, left)
            for component, node in small.items():
                if component in large:
                    a, b = left[component], right[component]
                    large[component] = _Node(a.mask | b.mask, (a, b))
                else:
                    large[component] = node
            stack.append(large)
    if len(seen) != len(components):
        raise ValueError("Tree leaves must list each vertex once.")
    return list(stack.pop().values())


def _build_tables(root: _Node, levels: Sequence[Fraction], neighbors: Sequence[int]) -> None:
    pending = [(root, False)]
    while pending:
        node, visited = pending.pop()
        if node.children is None:
            vertex = node.mask.bit_length() - 1
            outward = neighbors[vertex]
            node.table[0] = (Fraction(1), 0)
            if outward:
                node.table[outward] = (-levels[vertex], node.mask)
            else:
                node.table[0] = (1 - levels[vertex], 0)
            continue
        left, right = node.children
        if not visited:
            pending.extend(((node, True), (right, False), (left, False)))
            continue
        for a, (a_weight, a_rep) in left.table.items():
            for b, (b_weight, b_rep) in right.table.items():
                outward = (a ^ b) & ~node.mask
                weight = a_weight * b_weight
                if (a & b_rep).bit_count() % 2:
                    weight = -weight
                if outward in node.table:
                    old, representative = node.table[outward]
                    node.table[outward] = old + weight, representative
                else:
                    node.table[outward] = weight, a_rep | b_rep


def _prefixes_pass(root: _Node) -> bool:
    remaining = root.mask.bit_count()
    pending = [(root, {0: Fraction(1)})]
    while pending:
        node, context = pending.pop()
        if node.children is None:
            total = sum(weight * context[key] for key, (weight, _) in node.table.items())
            remaining -= 1
            if total < 0 or (not total and remaining):
                return False
            continue
        left, right = node.children
        # With the right subtree fixed off, use the empty subset of weight
        # one, even if its outward key aggregates other subsets.
        outside = ~node.mask
        left_context = {key: context[key & outside] for key in left.table}
        right_context = {}
        for b, (_, b_rep) in right.table.items():
            total = Fraction(0)
            for a, (weight, _) in left.table.items():
                term = weight * context[(a ^ b) & outside]
                total += -term if (a & b_rep).bit_count() % 2 else term
            right_context[b] = total
        pending.extend(((right, right_context), (left, left_context)))
    return True


def ppt(
    levels: Sequence[Fraction | int],
    edges: Iterable[tuple[int, int]],
    tree: Tree | None = None,
) -> bool:
    """Decide PPT for the supplied simple bipartite graph of crossing CZ edges.

    The tree uses vertex indices for its leaves and ordered pairs for its
    internal nodes. By default use a balanced tree in vertex-index order.
    Zero-coherence vertices are omitted after validation, and every positive
    component uses its own restriction of the tree. At maximum GF(2) cut
    rank r in the restricted trees, the two passes take O(n 4^r) exact
    arithmetic operations and store O(n 2^r) table entries. The method does
    not search for a low-rank tree.
    """
    coherences = tuple(map(Fraction, levels))
    n = len(coherences)
    if any(not 0 <= level <= 1 for level in coherences):
        raise ValueError("Coherences must lie in [0, 1].")
    edges = tuple(edges)
    _bucket_ppt((0,) * n, edges)
    if tree is None and n == 0:
        return True

    neighbors = [0] * n
    adjacency: list[list[int]] = [[] for _ in coherences]
    for u, v in edges:
        if coherences[u] and coherences[v]:
            adjacency[u].append(v)
            adjacency[v].append(u)
            neighbors[u] |= 1 << v
            neighbors[v] |= 1 << u
    components = [-1] * n
    for root, level in enumerate(coherences):
        if not level or components[root] >= 0:
            continue
        components[root] = root
        pending = [root]
        for vertex in pending:
            for neighbor in adjacency[vertex]:
                if components[neighbor] < 0:
                    components[neighbor] = root
                    pending.append(neighbor)

    for root in _restricted_trees(_balanced_tree(n) if tree is None else tree, components):
        _build_tables(root, coherences, neighbors)
        if not _prefixes_pass(root):
            return False
    return True
