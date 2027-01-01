# One physical history with a joint scale and graviton measurement

The Lean namespace is `ADM.Quantum.Osgood.Pair.History`. The entry theorem
`relational` in `TorusGravitonHistory` takes the input
`Sample.Reads a A (state β ρ w)`. The existential version
`exists_relational` keeps exactly the same detector family as its input.

## Constraint and preparation

For a known launch log scale \(s\) and relative log scale \(t\), the
physical input Hilbert space \(E\) is the translation-neutral sector.
The propagator \(U_h(r,t)\) is the actual two-time
`TorusAtlas.Clip.continuum` evolution from \(s+r\) to \(s+t\),
with parameter \((-4/c)/h\) for \(h>0\). The time argument of its
Hamiltonian is clipped at the ends of the chart. This supplies a
continuous extension to the whole real line. Clock accuracy is required
only on \([-a,a]\).

`flow` instantiates the generic history construction used for Gowdy.
The joint translations and the rigging map are
\[
 (W(d)x)(t)=U_h(t-d,t)x(t-d),\qquad
 \eta x=\int_{\mathbb R}U_h(t,0)x(t)\,dt .
\]
Averaging \(\langle x,W(d)y\rangle\) over all real \(d\) gives
\(\langle\eta x,\eta y\rangle\) on \(L^1\cap L^2\) tests. The
quotient by the null space with this inner product is complete and
unitarily identified with \(E\) at every scale. No nonzero invariant
vector exists in the original kinematical \(L^2\).
The normalized class `launch` evaluates to the vacuum at zero and
to `Pair.state β ρ w h t` at every \(t\). The code proves invariance
of the resulting solution under every joint translation.

## The measurement

The single-copy effects \(E_{h,k}\) and decoded outputs \(d_{h,k}\)
come from the finite binomial detector. A fixed query at \(t\) lifts by
transporting each effect to every slice. The lift commutes with all
\(W(d)\), preserves the test space and descends. Its probabilities and
uniform vanishing error agree with those of the corresponding reduced
states (`slice_born`, `slice_failure`).

For a probability measure \(\mu\) on relative log scale and a Borel
event \(B\subset\mathbb R^2\), the single joint effect at the
reference fibre is
\[
 J_h(B)=\sum_k\int_{\{t:(t,d_{h,k})\in B\}}
      U_h(t,0)E_{h,k}U_h(0,t)\,d\mu(t).
\]
The integrals are bounded-operator Bochner integrals. Norm continuity
follows from the continuum propagator. `joint_povm` proves that the
induced operator measure on the quotient is positive, self-adjoint,
normalized and countably additive in operator norm. Every event has a
lift commuting with the full translation group. `place_lift` and
`place_observable` remove any dependence on the auxiliary fibre used
to represent it. `law_group` gives one normalized averaging test
whose gauge-integrated matrix coefficients yield **all** joint-event
probabilities. No query time is supplied to this measurement.

The scale marginal is exactly \(\mu(V)I\) (`record_scale`).
The clock marginal is a finite POVM with effects averaged over the
same sampling law (`clock_povm`, `clock_event`). The additional law
\(\mu\) controls which scales are sampled. It is distinct from the
infinite Lebesgue group average defining the physical inner product.

## What the readings imply

For \(\mu(dt)=\mathbf1_{[-a,a]}(t)\,dt/(2a)\), the actual joint
Born law of the launch class is `law`. Its first coordinate is sampled
scale and its second coordinate is the clock display. As \(h\downarrow0\),

* `law_miss` gives vanishing probability of any fixed positive mismatch.
* `law_weak` gives the weak limit of the joint law against every bounded
  continuous real test as the pushforward of \(\mu\) by \(t\mapsto(t,t)\).
  In particular the observed marginal converges weakly to \(\mu\).
* For any fixed interval \([l,r]\subseteq[-a,a]\), \(l<r\),
  `law_bin` gives limiting bin probability \((r-l)/(2a)\), eventually
  greater than half that value. Conditional on the display being in
  this bin, the actual scale law converges to uniform on \([l,r]\)
  in total variation, with the bound uniform over all measurable
  scale events. In particular the conditional probability of scale
  in this same bin tends to one.

The argument bounds the error in every intersected scale event by
the probability that scale and display disagree on membership in
the bin. This mismatch tends to zero by dominated convergence away
from its boundary. The generic version `Concentrates.conditional`
works for every positive-mass bin with null boundary and every prior
supported on the calibration window. The result gives no guarantee
for bins whose probability tends to zero.

## Changes of parameter and scope

Import `TorusGravitonHistoryReparam` for the separate reparametrization
test. Given a continuous map \(t=\phi(\tau)\), pull back the dynamics by
\(U'(u,v)=U(\phi(u),\phi(v))\). The physical quotients are unitarily
identified by matching their data at corresponding fibres
(`compare_read`). This also intertwines the corresponding queried
observables. For the joint law, the detector display remains in the
original log-scale units. Pushing \((\tau,y)\) to \((\phi(\tau),y)\)
gives exactly the old law with prior \(\phi_*\mu'\)
(`compare_joint`). Thus the old sampled experiment is recovered when
\(\phi_*\mu'=\mu\) (`law_reindexed`). The identity also holds for a
continuous map that fails to be a coordinate change. No equality of
translation generators in different parameters is required or proved.

The uniform prior is an explicit experimental choice. For example,
uniform sampling of log scale corresponds to density proportional to
\(1/R\) in a positive scale \(R=e^{s+t}\). Uniform sampling of \(R\)
would give a different marginal. The scale marginal's independence of
the state shows why group averaging by itself cannot select that prior.

This is a constraint realization of a supplied reduced dynamics. It
requires the clipped quantization, the launch scale, the vacuum
preparation, and a detector satisfying the input calibration theorem.
The result gives a genuine correlation on the physical quotient. It
leaves open the derivation of this reduction or a preferred clock
from the unreduced Einstein constraints.
