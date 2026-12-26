# Identifying a blank and preparing one are different problems

[Study 26](README.md) · [Recovering the channel](GroundMap.md) · [Compatible apparatus](StationaryMeter.md)

Take the orthogonal data embeddings $X,Y$ recovered in the [stationary construction](GroundMap.md). The reflection $F=2G-I$ would take a blank to its matching output. Can the stationary system supply that blank?

**A ground state has blank probability exactly one half.** To get a certain blank, precisely half the state weight must lie outside the ground space, with the right coherence. If the ground constraint is also conserved and the apparatus is independent and stationary, even conditioning on a rare measurement result cannot raise the blank probability above one half. A relative measurement with a correlated reference is a separate question.

## The exact set of probabilities

Put $B=XX^\dagger$, $D=YY^\dagger$, $G=(X+Y)(X+Y)^\dagger/2$. For an arbitrary density matrix $W$, write $b,d,g$ for the probabilities of these three projections on separate copies. They need not be jointly measurable.

For positive data dimension a triple is attainable **if and only if**

$$
 b,d\ge 0,\qquad b+d\le 1,\qquad
 (2g-b-d)^2\le 4 b d,
$$

with $b+d=1$ required if $B+D=I$. This includes all mixed states.

Indeed $2g=b+d+2t$ where $t=\operatorname{Re}\operatorname{tr}(X^\dagger W Y)$. The nonnegative quadratic obtained by substituting $rX+Y$ into the state gives $t^2\le bd$. Conversely use

$$
 W_0=\frac{b B+d D+t(XY^\dagger+YX^\dagger)}{n},
 \qquad t=g-(b+d)/2,
$$

where $n$ is the data dimension. Completing the square proves positivity. Put weight $1-b-d$ on the orthogonal complement of both images, if needed. This proves sufficiency without a choice of input vector.

Equivalently $(b-d)^2\le 4g(b+d-g)$. At fixed $g$ the largest possible blank probability is

$$
 \boxed{b_{\max}(g)=\tfrac12+\sqrt{g(1-g)}} .
$$

Set $d=1-b$ and saturate the quadratic to attain it. In particular, $g=0.99$ allows at most $b\simeq0.5995$. At $g=1$, $b=d=1/2$. At $b=1$, $g=1/2$. The latter is a constraint on support and coherence. It does not specify how a preparation is made.

## What a click would do

Every density $W$ supported on $G$ is uniquely

$$
 W=(X+Y)M(X+Y)^\dagger/2,\qquad M=2X^\dagger W X.
$$

$M$ is itself a density. The normalized state on selecting a projective blank result is $2BWB=XMX^\dagger$, with probability $1/2$. It passes a subsequent ground test with probability $1/2$. On success the normalized state is exactly $W$ again. These are conditional statements about a proposed sequence of measurements. The order and implementation of that sequence have been supplied.

## What if the constraint must be conserved?

Two conditions on a model have different consequences.

* The state can be supported on $G$ while the allowed couplings need conserve only the separate additive charge of [the register model](GroundMap.md). Its inferred blank test respects that additive charge.
* If the projector penalty $I-G$ is itself a conserved system charge with independent stationary apparatus, every accessible effect $E$ commutes with $G$. In fact $F^\dagger E F=E$ and $FX=Y$, so
  $X^\dagger E X=Y^\dagger E Y$.
  No such outcome distinguishes any matching pair $XMX^\dagger,YMY^\dagger$. This includes coherent data inputs.

Every such effect incurs absolute probability error at least $1/2$ on some input when used as a blank test. The fair coin $I/2$ attains this worst-case error. This tests the effect on **all inputs**. On the ground sector alone the ideal blank probability is always $1/2$ and the coin matches it exactly. The conditioned states carry the difference.

The apparatus result follows in any basis. Let $H$ be the combined conserved quantity, $A$ the embedding with the apparatus prepared in a charge eigenstate, and $U,P$ the coupling and readout. The assumptions are $HA=A(G+qI)$ for a real offset $q$, $[H,U]=[H,P]=0$. Moving $H$ through the product shows that $(UA)^\dagger P(UA)$ commutes with $G$. This persists after mixing preparations. The choice of $I-G$ instead of $G$ reverses the sign and shifts the origin of the system charge, leaving the same commutant.

More strongly, every state commuting with $G$ has $b=d$. A branch with Kraus matrices of definite charge transfer preserves commutation, even when different transfers are combined and the branch renormalized. This covers the [finite stationary apparatus model](StationaryMeter.md) in an energy basis and iterates along each chosen sequence of outcomes. It rules out creating an *absolute* blank of probability above $1/2$ from those inputs, even if the apparatus can exchange charge. It says nothing about free access to a nonstationary resource or to a joint correlation between two systems.

The conservation question belongs to the Wigner–Araki–Yanase literature. [Loveridge and Busch](https://arxiv.org/abs/1012.4362) discuss the role of the apparatus and readout assumptions. [Marvian and Spekkens](https://arxiv.org/abs/1212.3378) relate exact measurement to asymmetry resources. The calculation here uses only finite matrices and the special two-side geometry. No dynamical law was used to derive the region or its preparation obstruction.

## Evidence

* [Ground states](formal/GroundEmbed.lean), [averages](formal/GroundMean.lean), [side algebra](formal/GroundSides.lean), [conditioning](formal/GroundSelect.lean).
* [Coherence inequality](formal/GroundOverlap.lean), [necessary region](formal/GroundRegion.lean), [positive construction](formal/GroundConstruct.lean), [block values](formal/GroundBlocks.lean), [sharp upper boundary](formal/GroundTight.lean), [spare weight](formal/GroundOutside.lean), [full converse](formal/GroundAttain.lean).
* [Indistinguishability and minimax error](formal/GroundSymmetry.lean), [joint apparatus](formal/GroundPointer.lean), [postselected preparations](formal/GroundPrepare.lean).
* [Numerical check](checks/ground_start.py) reconstructs mixed-state probabilities, saturates the optimal boundary, and conditions on resolved outputs of a mixed apparatus with charge exchange.
