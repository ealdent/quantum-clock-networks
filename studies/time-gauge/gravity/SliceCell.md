# Finite position-tag measurements and positive-frequency compression

For a measurable tag $r\mapsto i$ with finitely many labels and measurable
singletons, `Cell.proj` multiplies by the indicator of the corresponding
fiber. Its product with another label projection vanishes for different
labels and gives the original projection for equal labels. The finite sum
is the identity. All operator identities are on $L^2(\mathbb R)$, including
tags with discontinuous boundaries and fibers of zero measure.

`Cell.event hm s` is the sum over a finite set $s$ of labels. It is a
self-adjoint contraction and a projection. It fixes a state supported in a
region whose labels belong to $s$ and kills a state supported outside the
event. `proj_dirac` and `event_dirac` prove the full-space observable
property on the given direct bundle core. `proj_approx` and `event_approx`
give convergence of the action on each fixed boosted input after Hardy
compression.

If $J$ is the Hardy inclusion and $P_s$ an event, its physical effect obeys

$$\operatorname{Re}\langle x,J^*P_sJx\rangle
  =\|P_sJx\|^2\in[0,\|x\|^2].$$

The compressed label effects are self-adjoint and sum to the identity.
This is a normalized finite POVM. Neither exact projectivity nor exact
constraint commutation is asserted after compression.
