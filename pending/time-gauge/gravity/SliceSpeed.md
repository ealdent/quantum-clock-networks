# Instantaneous speed of the Einstein shear detector

Import `SliceSpeed` and open `ADM.Slice`. Use the same `Motion.Launch`,
`Window`, `WaveBounds`, wave frame β, and shear width ρ as in `SliceTravel`.
The existence theorem `einstein_travel` supplies such launches for either sign
of the nonzero branch, any initial logarithmic scale and any of the five
shears, with arbitrarily small nonzero kick.

For each \(h>0\), take the time-independent physical contraction
\(Y_h=\) `Motion.Readout.meter a ρ j h` on the translation-neutral Hilbert
space and the actual path `Sharp.Free.path β ρ w h`. Write \(V_h(t)\)
for its Heisenberg view and \(\dot V_h(t)\) for `velocity`. Let
\[
 v=\text{Readout.speed}(u,a,j,p)>0,\qquad K=\text{pathPrice}(w).
\]
`speed_floor` proves, for any fixed \(0\le L<v\), that for all sufficiently
small positive h the following hold simultaneously at **every** \(|t|\le T\).
\[
 \|\dot V_h(t)\|\ge L,\qquad
 \|V_h(t)\dot V_h(t)-\dot V_h(t)V_h(t)\|
       \ge h\, L^2/(2K).
\]
`speed_exact q w hb β ρ` takes \(L=v/2\). `speed_commutator` chooses one
positive coefficient for all β and ρ, though the small-h threshold can
depend on them. `meter_velocity_bound β ρ w j` gives a finite speed ceiling
for all positive h and all real t, without any launch hypothesis.
`speed_uniform` packages the three estimates on the segment.

## Why the uniform estimate holds

1. `rate_strong` in `SliceSpeedBase` uses the
   existing barrier readout for a jointly continuous varying rate symbol.
   The operator norm error of the true scaled bracket from the quantized
   classical rate is \(O(h)\) uniformly in time by `physical_bracket`.
   Conjugation back to the initial state preserves the residual norm. The
   same bracket estimate and a uniform bound on its symbol give the
   small-h speed ceiling. For \(h\ge1\) the direct bound \(2K/h\) suffices.
2. `pointer_bracket` identifies this symbol with the derivative of the
   normalized metric shear on the trajectory. Hamilton's equation gives
   the identity on the open segment. Joint continuity and smoothness of
   the homogeneous trajectory extend it to both endpoints.
   `meter_velocity_limit` proves, for every localized initial family,
   \[
   \sup_{|t|\le T}\|(\dot V_h(t)-P'(t)I)\psi_h\|\longrightarrow0,
   \qquad P=\text{Readout.pointer}(u,a,\gamma,j).
   \]
   This is convergence on the chosen family. The rate need not approximate
   a scalar in operator norm.
3. `meter_expect_floor` bounds the real expectation of the velocity below
   by L. One explicit coherent input from `Segment.localized` suffices
   for the operator estimate. The Landau inequality `velocity_bound`
   then yields the stated commutator bound.

## Arbitrarily short separations

`meter_increase q w hb hp hL` proves, with the same fixed initial packet
at each h, that the expectation of \(V_h(t)\) minus that of \(V_h(r)\)
is at least \(L(t-r)\) for **all** \(-T\le r\le t\le T\), with a single
small-h threshold. The same lower bound holds for the operator distance.
The estimate concerns mean readings. It gives no shot count for resolving
arbitrarily close times. Time here is the
reduced logarithmic-scale coordinate. Identifying the detector with a
specific local spacetime operator requires a separate representation.
