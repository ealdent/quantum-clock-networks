# A single shear fluctuation of the nonlinear Einstein clock

Import `TorusFluctShear` and open `ADM.Quantum.Osgood.Noise`. This is
a global increment estimate for the clipped classical symbol that is
quantized by the actual continuum anti-Wick clock. No assumption on
the total occupation number or decay of the label is used.

## Result

Let `w : Window u a` on the de Sitter chart at log scale s with
branch parameter \(c\ne0\). Fix the positive shear width \(\rho\).
Take any frame \(\beta\), unit \(m=\beta.\mathrm{unit}>0\),
\(|t|\le a\), shear \(j\in\{0,\ldots,4\}\), \(i=\operatorname{inl}(j)\),
and complex labels z. Let \(r=s+t\), let \(z_0\) set site i to zero
while leaving all other labels unchanged, and put
\[
 \begin{aligned}
 K(z)&=(\text{clockK }\beta\,\rho\,w\,t).\text{value}(z),\\
 E_0&=\text{vacuumEnergy}\bigl(\text{weaken}
     (\text{data }\beta\,\rho\,w.\text{pos}\,m\,r\,z_0)\bigr),\\
 \lambda(r)&=(-4/c)\,e^{-3r}\rho^2 .
 \end{aligned}
\]
The Lean names are `erase j z`, `spectator β ρ w j t z` and
`linearPrice c r ρ`. Then `shear_precise w ρ` proves that one constant
\(C\ge0\), independent of the frame, unit, site, time and labels, satisfies
\[
 |K(z)-K(z_0)-2m^2\lambda(r)(\Im z_i)^2|
 \le C\big[(m|z_i|)^{9/4}+m|z_i|\,E_0^{5/8}\big].
\]
`shear_expansion w ρ j` gives the convenient majorant
\[
 C(1+|z_i|^4)\big(m^{9/4}+m E_0^{5/8}\big)
\]
for \(m\le1\). The proof of the stronger estimate needs no restriction
other than positivity. `spectator_update` proves exact independence of
the selected complex variable. `spectator_nonnegative` and `spectator_le`
give \(0\le E_0\le E(z)\) by an exact positive decomposition.

## Proof

1. `point_freeze` identifies replacing this one label by zero with
   erasing the selected homogeneous coordinates in the actual clipped
   position and momentum. `mass_split` and `energy_split` show that
   the removed terms are \(X_j^2+P_j^2\) in comoving mass and
   \(X_j^2+4e^{-4r}P_j^2\) in comparison energy.
2. `line` restores the two clipped coordinates together, leaving the
   spectator fixed. The line stays in the chart window, and the
   comoving size never exceeds the final size. `oscillator_line` gives
   the linearized differential along the line at fraction \(\tau\)
   as \((-4/c)2e^{-3r}\tau P_j^2\). The spatial stiffness of a constant
   mode vanishes. `difference_deriv` therefore subtracts exactly
   \((-4/c)e^{-3r}P_j^2\tau^2\).
3. `increment` applies the scalar mean value theorem to this difference.
   The nonlinear ADM estimate `rapid_remainder` at order zero bounds
   the error by \(B y^{5/4}(|X_j|+|P_j|)\), where y is comoving size.
   `mass_power` bounds \(y^{5/4}\) by
   \((\text{timeBudget}(s,a) E_0)^{5/8}+(|X_j|+|P_j|)^{5/4}\).
   The clipped coordinates obey
   \(|X_j|+|P_j|\le \sqrt 2(\rho^{-1}+\rho)m |z_i|\).
4. The raw momentum is \(\sqrt2\,m\rho\,\Im z_i\). Its square gives the
   displayed coefficient. The difference between the squared clipped
   and raw momentum vanishes for \(|P_{\rm raw}|\le a/2\).
   Outside this region the clipping contracts the coordinate, so
   the discrepancy is bounded by
   \((2/a)^{1/4}|P_{\rm raw}|^{9/4}\). `square_clip` and `clip_error`
   prove this globally, including arbitrarily large labels.

The bound concerns one variable of a time-dependent symbol on the
full chart. Passing to quantum fluctuation dynamics also requires
integrated spectator-energy control and the relevant matrix-element
estimates. The result alone makes no claim of norm convergence for
the full interacting quantum propagator.

## Verification

The ten Lean files contain 46 theorems and 18 definitions. All compiled
incrementally with `--trust=0 -DwarningAsError=true -j2`. A separate
`#print axioms` audit of all 64 declarations found only `propext`,
`Classical.choice` and `Quot.sound`. No extra Mathlib overlay is needed
beyond that of `TorusOrbitEnergy`.
