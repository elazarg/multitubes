"""Pass scalar budgets along a forest of blocks joined at single vertices."""

from collections.abc import Callable, Iterable, Sequence
from typing import TypeVar


Budget = TypeVar("Budget")
Cost = TypeVar("Cost")
Residual = TypeVar("Residual")


def fold(
    budgets: Sequence[Budget],
    blocks: Iterable[Sequence[int]],
    remaining: Callable[[Budget, Iterable[Cost]], Residual | None],
    cost: Callable[[int, int, dict[int, Residual]], Cost | None],
) -> bool:
    """Process each block and vertex after its children in the incidence forest.

    The budgets are indexed by vertex. Each nonempty block lists distinct
    vertices. At a vertex, `remaining` takes its budget and the costs of its
    child blocks. At a block, `cost` takes its input index, parent vertex
    index and a mapping from child vertex indices to residual budgets.
    Either callback can return None to indicate infeasibility. The entire
    incidence graph is validated before either callback is called.
    """
    n = len(budgets)
    block_vertices = tuple(tuple(block) for block in blocks)
    incidence: list[list[int]] = [[] for _ in range(n + len(block_vertices))]
    for node, vertices in enumerate(block_vertices, start=n):
        if not vertices:
            raise ValueError("A block must contain at least one vertex.")
        if any(type(vertex) is not int or not 0 <= vertex < n for vertex in vertices):
            raise ValueError("Block vertices must be valid vertex indices.")
        if len(set(vertices)) != len(vertices):
            raise ValueError("A vertex may occur only once within a block.")
        for vertex in vertices:
            incidence[node].append(vertex)
            incidence[vertex].append(node)

    parent = [-2] * len(incidence)
    order = []
    for root in range(n):
        if parent[root] != -2:
            continue
        parent[root] = -1
        pending = [root]
        for node in pending:
            order.append(node)
            for neighbor in incidence[node]:
                if neighbor == parent[node]:
                    continue
                if parent[neighbor] != -2:
                    raise ValueError("The block-vertex incidence graph must be a forest.")
                parent[neighbor] = node
                pending.append(neighbor)

    residuals: dict[int, Residual] = {}
    costs: dict[int, Cost] = {}
    for node in reversed(order):
        children = (child for child in incidence[node] if child != parent[node])
        if node < n:
            residual = remaining(budgets[node], (costs[child] for child in children))
            if residual is None:
                return False
            residuals[node] = residual
        else:
            required = cost(node - n, parent[node], {child: residuals[child] for child in children})
            if required is None:
                return False
            costs[node] = required
    return True
