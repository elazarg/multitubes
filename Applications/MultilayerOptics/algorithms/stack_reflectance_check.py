#!/usr/bin/env python3
"""Check the value at every state by substitution and rooted witnesses in reflectance units."""

import json
import random
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from functools import cmp_to_key
from pathlib import Path

from stack_reflectance import DEMO, Bound, Layer, Surd, brightest_stacks, encode_bounds
from stack_reflectance import decimal_display, from_json, outgoing_edges
from max_coupled_networks import compare
from strongly_polynomial_networks import apply_matrix, roots


def physical_matrix(layer):
    r, t = Q(layer.r), Q(layer.t)
    if t == 0:
        return Q(0), r, Q(0), Q(1)
    return t*t - r*r, r, -r, Q(1)


def walk_matrix(layers, state, walk):
    a, b, c, d = Q(1), Q(0), Q(0), Q(1)
    for i in walk:
        if type(i) is not int or not 0 <= i < len(layers) or layers[i].source != state:
            raise ValueError("invalid step in rooted walk")
        state = layers[i].target
        e, f, g, h = physical_matrix(layers[i])
        a, b, c, d = e*a + f*c, e*b + f*d, g*a + h*c, g*b + h*d
    return state, (a, b, c, d)


def cycle_limit(matrix, start):
    """Monotone iteration converges to the nearest fixed point in its direction of travel."""
    delta = compare(apply_matrix(*matrix, start), start)
    if delta == 0:
        return start
    a, b, c, d = matrix
    fixed = [x for x in roots(c, d-a, -b)
             if compare(x, Surd(Q(0))) >= 0 and compare(x, Surd(Q(1))) <= 0
             and compare(x, start) == delta]
    return (min if delta > 0 else max)(fixed, key=cmp_to_key(compare))


def check_certificates(states, start, backing, layers, bounds):
    """Prove all upper bounds edge-wise and each lower bound from its physical stack family."""
    if set(states) != set(bounds):
        raise ValueError("certificate states differ from model")
    reachable = {start}
    for _ in states:
        reachable.update(e.target for e in layers if e.source in reachable)
    if reachable != {state for state in bounds if bounds[state] is not None}:
        raise ValueError("incorrect reachability")
    if compare(Surd(Q(backing)), bounds[start].reflectance) > 0:
        raise ValueError("start bound below backing")
    for layer in layers:
        if layer.source in reachable:
            image = apply_matrix(*physical_matrix(layer), bounds[layer.source].reflectance)
            if compare(image, bounds[layer.target].reflectance) > 0:
                raise ValueError("layer exceeds reported bound")
    for target in reachable:
        bound = bounds[target]
        base, prefix = walk_matrix(layers, start, bound.prefix)
        value = apply_matrix(*prefix, Surd(Q(backing)))
        if bound.cycle:
            end, cycle = walk_matrix(layers, base, bound.cycle)
            if end != base:
                raise ValueError("cycle is open")
            value = cycle_limit(cycle, value)
        end, tail = walk_matrix(layers, base, bound.tail)
        if end != target:
            raise ValueError("witness ends at another vertex")
        if compare(apply_matrix(*tail, value), bound.reflectance) != 0:
            raise ValueError("witness value differs from bound")


def verifies(request, answer):
    """Verify a parsed JSON certificate against the physical model without solving it."""
    try:
        states, start, backing, layers = from_json(request)
        outgoing_edges(states, start, backing, layers)
        bounds = {}
        for state, record in answer.items():
            if record is None:
                bounds[state] = None
                continue
            if set(record) != {"exact", "decimal", "prefix", "cycle", "tail"}:
                return False
            exact = record["exact"]
            if (not isinstance(exact, list) or len(exact) != 3
                    or any(type(x) not in (str, int) for x in exact)):
                return False
            p, q, r = map(Q, exact)
            if r < 0:
                return False
            value = Surd.make(p, q, r)
            walks = [record[k] for k in ("prefix", "cycle", "tail")]
            if any(not isinstance(walk, list) for walk in walks):
                return False
            if (compare(value, Surd(Q(0))) < 0 or compare(value, Surd(Q(1))) > 0
                    or record["decimal"] != decimal_display(value)):
                return False
            bounds[state] = Bound(value, *(tuple(walk) for walk in walks))
        check_certificates(states, start, backing, layers, bounds)
        return True
    except (ArithmeticError, AttributeError, KeyError, TypeError, ValueError):
        return False


def run(states, start, backing, layers):
    bounds = brightest_stacks(states, start, backing, layers)
    check_certificates(states, start, backing, layers, bounds)
    return bounds


def checks():
    bounds = run(*from_json(DEMO))
    assert compare(bounds["A"].reflectance, Surd.make(Q(1), Q(-1, 4), Q(5))) == 0
    assert compare(bounds["B"].reflectance, Surd.make(Q(16, 11), Q(-4, 11), Q(5))) == 0

    encoded = json.loads(json.dumps(encode_bounds(bounds)))
    assert verifies(DEMO, encoded)
    for field, wrong in [("cycle", []), ("prefix", [True]), ("exact", ["1", "0", "0"]),
                         ("decimal", "0.5"), ("tail", [0])]:
        changed = encoded | {"B": encoded["B"] | {field: wrong}}
        assert not verifies(DEMO, changed)

    with tempfile.TemporaryDirectory() as tmp:
        model = Path(tmp) / "model.json"
        cert = Path(tmp) / "certificate.json"
        model.write_text(json.dumps(DEMO))
        solver = Path(__file__).with_name("stack_reflectance.py")
        solved = subprocess.check_output([sys.executable, solver, model], text=True)
        for content, expected in [(solved, 0), (json.dumps(changed), 1), ("{", 1)]:
            cert.write_text(content)
            proc = subprocess.run([sys.executable, "-O", __file__, model, cert],
                                  capture_output=True, text=True, check=False)
            message = "valid" if expected == 0 else "invalid"
            if proc.returncode != expected or proc.stdout.strip() != message:
                raise RuntimeError("file certificate round-trip failed")
    # Same supremum one, attained by a perfect mirror at one state and only a limit at another.
    states = ["bare", "limit", "mirror", "absorber", "isolated"]
    layers = [Layer("bare", "limit", Q(1, 2), Q(1, 2)),
              Layer("limit", "limit", Q(1, 2), Q(1, 2)),
              Layer("bare", "mirror", 1, 0), Layer("mirror", "absorber", 0, Q(1, 2)),
              Layer("bare", "absorber", Q(1, 8), 0), Layer("isolated", "bare", 1, 0)]
    bounds = run(states, "bare", 0, layers)
    assert bounds["limit"].cycle and not bounds["mirror"].cycle
    assert bounds["isolated"] is None and bounds["bare"].reflectance.p == 0
    assert bounds["absorber"].reflectance == Surd(Q(1, 4))
    run(states, "bare", 1, layers)

    rng = random.Random(314159)
    for _ in range(200):
        states = list(range(rng.randint(1, 5)))
        layers = []
        for _ in range(rng.randint(0, 12)):
            r = rng.randrange(5)
            t = rng.randrange(5-r)
            layers.append(Layer(rng.choice(states), rng.choice(states), Q(r, 4), Q(t, 4)))
        run(states, rng.choice(states), Q(rng.randrange(5), 4), layers)

    print("Optical certificates passed for the worked example, endpoint cases and 200 graphs.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        checks()
    elif len(sys.argv) == 3:
        try:
            valid = verifies(*(json.loads(Path(path).read_text()) for path in sys.argv[1:]))
        except (OSError, ValueError):
            valid = False
        print("valid" if valid else "invalid")
        sys.exit(0 if valid else 1)
    else:
        sys.exit("usage: stack_reflectance_check.py [model.json certificate.json]")
