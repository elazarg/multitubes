# Web of trust

A web of trust can be read as transport of evidence. Vertices are identities, keys,
organizations, or trust contexts. An edge is an endorsement, certification, delegation, or
referral. Its map describes what evidence at the source can establish at the target; composing
edge maps gives the semantics of an endorsement chain.

The useful separation is between three operations:

- **transport**, which extends one piece of evidence across one endorsement;
- **constraint**, which requires a global assignment to retain every locally justified result;
- **aggregation**, which combines evidence arriving through different chains.

For set-valued evidence, a sound assignment is a lax section:

```text
transfer e (evidence at source e) ⊆ evidence at target e.
```

When transfers preserve arbitrary unions, path closure is the least sound assignment containing
the chosen root evidence. Membership in that closure has a direct certificate: some trusted
source and some typed endorsement chain transport a seed record to the requested record.

Evidence records may retain issuers, subjects, capabilities, signatures, confidence, and the
principals contributing to their provenance. This avoids collapsing the model prematurely to a
single score. Fibers may vary by trust context, and transfers may be noninvertible or relational.
Scalar attenuation and max-product trust remain available as simpler specializations.

The wider transport vocabulary suggests further models. Holonomy describes circular
endorsement and possible self-amplification. Graded relations measure confidence loss along a
chain. Residuals support backward queries asking what source evidence would suffice for a target
claim. Exact, lax, and oplax modes can distinguish delegation, lower evidence guarantees, and
upper policy constraints; negative evidence should generally be represented explicitly rather
than identified with the opposite inequality.

Cryptographic validity, revocation, time, identity resolution, Sybil resistance, collusion, and
independence requirements are separate semantics. Policies such as requiring several distinct
introducers need evidence records that retain those introducers, or a richer aggregation layer;
they do not follow from scalar path propagation alone.

[`ThresholdPolicy.lean`](WebOfTrust/ThresholdPolicy.lean) gives a finite example of that richer
aggregation. Two seed tokens travel to a common context, and a monotone threshold edge releases a
third token only after both have arrived. The threshold map does not preserve unions: neither seed
alone triggers it, while their union does. A reverse-ordered sweep therefore needs two passes.
The generic local-relaxation theory certifies the resulting fixed sweep as the least sound
assignment above the seeds.

This example marks the boundary of the all-path union formula. Individual path images do not
combine evidence at an intermediate vertex, while local relaxation repeatedly aggregates the
current values before transporting them. The finite computation models a logical threshold only;
it does not establish cryptographic validity, independence of endorsers, probability, or truth.

Scalar beliefs show what holonomy does to circular endorsement. Take beliefs in $[0,1]$ about one
proposition, endorsements that apply a likelihood ratio, pass through an introducer who errs, or
attenuate, and let each agent believe what its most persuasive chain supports. A closed walk of
endorsements whose likelihood ratios multiply to more than one is a dormant echo chamber: zero
belief is consistent, and so is the level to which it amplifies a trace of belief. A closed walk of
Bayes updates can certify certainty with no evidence, whatever its ratios. Every self-consistent
state is the least state joined with such generators; at most one state is stable, and it is
identified exactly. When every closed walk passes through a fallible relay, the equilibrium is
unique and its one-sided derivatives in an error rate are computed exactly. The model aggregates by
maximum, not by fusing independent evidence, which lies outside it.
[Belief states, stability and sensitivity](algorithms/trust-states.md)
