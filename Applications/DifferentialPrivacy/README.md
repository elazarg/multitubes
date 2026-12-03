# Binary differential privacy

A curator wants to release one randomized bit. At each dataset the curator promises an interval
for the probability of output 1. Neighboring datasets have a public privacy factor, which can
vary by pair. Does any mechanism meet all the promises?

The solver returns the least feasible probability at each dataset, together forming one
mechanism. When the promises conflict, it gives a chain of neighboring datasets along which
one starting floor forces a probability above the terminal cap. Both answers carry exact
rational certificates.

For example, consider a chain A—B—C with privacy factor 2 on both links. If the probability at
A is at least 90%, privacy for output 0 forces at least 80% at B, then at least 60% at C.
A cap of 60% at C is feasible. Changing the cap to 59% makes those same two links a witness
of infeasibility.

The example and the certificate checks run from the repository root.

```sh
python3 Applications/DifferentialPrivacy/algorithms/binary_privacy.py <<'JSON'
{"bounds":{"A":["9/10",1],"B":[0,1],"C":[0,"59/100"]},"edges":[["A","B",2],["B","C",2]]}
JSON
python3 Applications/DifferentialPrivacy/algorithms/binary_privacy_check.py
```

The first command returns a conflict from A to C through edge indices `[0, 1]`, with forced
probability `"3/5"`. Replacing `"59/100"` by `"3/5"` yields the feasible probabilities
`{"A":"9/10","B":"4/5","C":"3/5"}` and their derivation.

[Algorithm, proof, input format and certificate verification](algorithms/binary-privacy.md)

The standalone Lean package proves that the four binary privacy inequalities are equivalent
to a lax section, derives the interval feasibility criterion, and checks the three-dataset
contradiction above. Build from the repository root with the following command.
[Lean formalization](DifferentialPrivacy.lean)

```sh
(cd Applications/DifferentialPrivacy && lake build)
```
