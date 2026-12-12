"""Compare time expansion with synchronous iteration from every initial state."""

from itertools import product
from random import Random

from finite_observations import Conflict, Edge, Observation
from periodic_observations import solve_periodic


def check(seed=2397, trials=1500):
    rng = Random(seed)
    conflicts = 0
    for _ in range(trials):
        n = rng.randrange(5)
        sizes = [rng.randrange(1, 5) for _ in range(n)]
        floors = [rng.randrange(d) for d in sizes]
        edges = []
        for _ in range(rng.randrange(3 * n + 1)):
            u, v = rng.randrange(n), rng.randrange(n)
            table = sorted(rng.randrange(sizes[v]) for _ in range(sizes[u]))
            edges.append(Edge(u, v, table))
        period = rng.randrange(1, 6)
        bounds = []
        for _ in range(rng.randrange(3 * n + 1)):
            v = rng.randrange(n)
            obs = Observation(rng.choice(("lower", "upper")), v, rng.randrange(sizes[v]))
            bounds.append((rng.randrange(period), obs))

        orbits = []
        for initial in product(*(range(d) for d in sizes)):
            x = initial
            orbit = []
            for _ in range(period):
                orbit.append(x)
                y = floors.copy()
                for e in edges:
                    y[e.target] = max(y[e.target], e.table[x[e.source]])
                x = tuple(y)
            if x == initial:
                orbits.append(tuple(orbit))

        def admissible(orbit, i):
            t, o = bounds[i]
            value = orbit[t][o.vertex]
            return value >= o.level if o.kind == "lower" else value <= o.level

        def solutions(indices):
            return [a for a in orbits if all(admissible(a, i) for i in indices)]

        answer = solve_periodic(period, sizes, edges, floors, bounds)
        if isinstance(answer, Conflict):
            conflicts += 1
            ids = answer.indices
            assert not solutions(ids)
            assert all(solutions(ids[:i] + ids[i+1:]) for i in range(len(ids)))
        else:
            feasible = solutions(range(len(bounds)))
            assert answer in feasible
            assert all(w[t][v] <= answer[t][v] for w in feasible
                       for t in range(period) for v in range(n))
    print(f"{trials} systems, {conflicts} minimal conflicts, {trials-conflicts} greatest trajectories")


if __name__ == "__main__":
    check()
