# Local commutation tests for displaced ADM normals

Import `SplitFlatLocal` and open `ADM.Split.FlatPair`. The operator
`minusP x` uses the momentum component 22 minus 11. Its commutator
direction is `count n * pulse x` by `minusP_varies`. The sign follows
from the momentum-first ordering in the Dirac commutator.

Every curvature word contains only metric coordinates. Every kinetic
word stays at a single site. `normal_support` proves this for any lapse
on every grid, even when different offsets coincide. A displacement
multiplies the commutator directions by d and leaves this locality intact.

For distinct x and y, coordinate-only words commute with both coordinate
tests. A single-site word commutes with both tests at one or both of the
two sites. Consequently a linear functional vanishes on the displaced
normal if it vanishes on those three classes. `normal_induction` gives
the uniform-lapse statement and `smeared_induction` permits any lapse.
