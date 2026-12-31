# Time resolution of the vacuum pulse test

Import `SlicePulseRate` in `ADM.Slice.Kick`. Use the same bounded shear \(Y_h\), Heisenberg reading \(R_h(t)\), unitary \(V_h=\exp(iapY_h/h)\), classical reading \(d(t)\) and launch parameters as in [SliceKick.md](SliceKick.md). Define the real contrast
\[
 C_h(t)=\operatorname{Re}\{\langle V_h\Omega,R_h(t)V_h\Omega\rangle
                  -\langle\Omega,R_h(t)\Omega\rangle\}.
\]
The kick and both initial states are independent of which times are later queried.

`vacuum_bracket` uses the exact Hamilton equation on the central trajectory. Its detector reading is constant in scale time, so its classical bracket vanishes. Joint continuity extends that identity to both endpoints. `vacuum_rate` transfers it to a uniform strong limit for the exact quantum velocity on the vacuum. On the pulsed vacuum, `pulse_localized` and `meter_velocity_limit` give the moving Einstein velocity. Hence `commutator_rate` shows
\[
 \sup_{|t|\le T}\| [\dot R_h(t),V_h]\Omega - d'(t)V_h\Omega\|\longrightarrow0 .
\]
The derivatives are Heisenberg derivatives in the marked logarithmic scale coordinate. `contrast_derivative` and `rate_limit` give \(C'_h\to d'\) uniformly. There is no differentiation of an uncontrolled semiclassical remainder.

For every \(\delta>0\), `strong_secant` and `secant_limit` bound the respective errors by \(\delta|t-r|\) on the entire square of query times once \(h>0\) is sufficiently small. The scalar error is
\[
 |C_h(t)-C_h(r)-(d(t)-d(r))|\le\delta|t-r|.
\]
Thus for **every** \(0<L<\mathrm{speed}\), a single small-\(h\) threshold works simultaneously for all \(-T\le r\le t\le T\), including pairs depending on \(h\). With \(B=R_h(t)-R_h(r)\), `increase` and `intervals` give
\[
 L(t-r)\le C_h(t)-C_h(r)\le(a|p|/h)\,\|[Y_h,B]\|.
\]
`from_origin` specializes to \(L|t|\le (a|p|/h)\|[Y_h,R_h(t)]\|\) for **every** \(|t|\le T\), including arbitrarily short nonzero times of either sign. `velocity_floor` gives \(L\le(a|p|/h)\|[Y_h,\dot R_h(t)]\|\). `commuting_increments` and `commuting_origin` give lower bounds \(L|t-r|/2\) and \(L|t|/2\) on operator distance from the initial meter's commutant without a norm cap on replacements.

The commutator is with the initial meter throughout. A commutator between two arbitrary later readings does not follow from the increment estimate alone. The results concern mean responses and strong errors on specified preparations. No finite-sample resolution, measurement backreaction law, or fixed cost of the pulse as \(h\) decreases is asserted.
