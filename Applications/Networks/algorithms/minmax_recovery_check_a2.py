"""Under (K), the plain A2 weights (after the positivity reduction) decide finiteness exactly."""
import random
from collections import Counter
from minmax_recovery_core import lfp_bruteforce, random_net, condition_k, INF
from minmax_recovery_check_finiteness import predicted_infinite
stats = Counter()
for kind, seed in [("mobius", 31), ("affine", 32), ("identity-prone", 33)]:
    rng = random.Random(seed)
    for _ in range(600):
        net, raw = random_net(rng, 5, 8, kind)
        nmin = 1
        for v in range(len(net.vertices)):
            if net.is_min[v]:
                nmin *= 1 + len(net.incoming[v])
        if nmin > 400:
            continue
        truth = [x is INF for x in lfp_bruteforce(net)]
        mp = predicted_infinite(net, tie="A2")
        if mp is None:
            continue
        k = condition_k(net)
        stats[("K" if k else "not K", "A2 wrong" if mp != truth else "A2 right")] += 1
print(dict(stats))
assert stats[("K", "A2 wrong")] == 0
print("A2 exact under (K).")
