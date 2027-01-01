# A fixed-time unequal-shear test

Import `SliceKick`. The results live in `ADM.Slice.Kick`. Write \(Y_h\) for the initial bounded, dimensionless shear meter `Motion.Readout.meter a ρ j h` and \(R_h(t)\) for `future β ρ w j h t`, its Heisenberg evolution under the actual clipped continuum Hamiltonian on the translation-neutral Hilbert space. The parameter \(h>0\) is Planck's constant in these units. A launch `q : Motion.Launch u a j p T ε γ` fixes a nonzero homogeneous momentum \(p\) in shear \(j\), zero initial shear, and a classical solution on \([-T,T]\). Its normalized reading is \(d(t)=\) `Motion.Readout.pointer u a γ j t`.

**One initial experiment.** Let \(\Omega\) be the physical vacuum and
\[
 V_h=\exp(iapY_h/h).
\]
`pulse_eq_kick` and `pulse_unitary` identify this exact unitary. `invisible` proves that for every bounded \(B\) commuting with \(Y_h\), all \(x\) satisfy
\(\langle V_hx,BV_hx\rangle=\langle x,Bx\rangle\)
at every positive \(h\). Yet `vacuum_shift` gives
\[
 \sup_{|t|\le T}\| (V_h^* R_h(t) V_h-R_h(t)-d(t)I)\Omega\|\to0 .
\]
Equivalently `vacuum_commutator` tests \([R_h(t),V_h]\Omega\) against \(d(t)V_h\Omega\). `contrast_limit` is the corresponding difference of physical mean readings. The same two preparations work for the whole interval. One can choose to pulse or leave the initial vacuum unchanged before choosing the readout time. These are alternative preparations, with no assumption of simultaneous projective readout.

**Bounds at every fixed time.** `fixed` gives, for every \(\delta>0\) and all sufficiently small positive \(h\), simultaneously for \(|t|\le T\),
\[
 \frac{a|p|}{h}\|[Y_h,R_h(t)]\|\ \ge\ |d(t)|-\delta .
\]
For any \(0<\tau\le |t|\le T\), `fixed_lower` supplies \(h\,v|t|/(2a|p|)\) as a lower bound on the commutator norm, with \(v=\) `Motion.Readout.speed u a j p` strictly positive. `vacuum_obstruction` allows **any** bounded replacement \(B\). If \(e_x(B)=|\operatorname{Re}\langle x,(B-R_h(t))x\rangle|\), then
\[
 e_\Omega(B)+e_{V_h\Omega}(B)+\frac{a|p|}{h}\|[Y_h,B]\|\ \ge\ |d(t)|-\delta .
\]
Consequently every replacement commuting with the initial reading lies at operator distance at least \((|d(t)|-\delta)/2\) from \(R_h(t)\). The small-\(h\) threshold is independent of the replacements. `realized` combines these conclusions with `Motion.small_windows` and `Motion.launch`, giving arbitrarily small nonzero launches for every sufficiently small chart radius. `Motion.Launch.geometry` links these data to the vacuum Einstein equation, nonzero tidal tensor and calibrated proper time.

**Analytic estimate and a signed witness.** The exactly neutral coherent line \(\psi_h(r)=\) `packet ρ j h r` is the image of
\[
 (2\pi)^{-1/4} e^{-x^2/4}\exp(i r x/(\sqrt2\,\rho\sqrt h)).
\]
The physical shear seat fixes the other modes in vacuum at preparation. `seat_source` proves the identification with the full coherent source for every finite cylinder simultaneously. The actual evolution retains the infinite wave sector. In these position coordinates the shear is Gaussian convolution of the physical saturation with gain \(k=\sqrt{2h}/(a\rho)\). The bound on its difference from \(kx/2\) is \(32 k^3(m_3+|x|^3)\), where \(m_3=\int\sqrt{2/\pi}\,e^{-2v^2}|v|^3\,dv\). Thus `generator_error` yields
\[
 \|\partial_r\psi_h(r)-(ia/h)Y_h\psi_h(r)\|\le C\sqrt h,
 \quad C=32a(\sqrt2/(a\rho))^3\|(m_3+|x|^3)(2\pi)^{-1/4}e^{-x^2/4}\|_2.
\]
`pulse_close` integrates the error to \(|p|C\sqrt h\) on the vacuum. This proves the pulsed preparation is localized at the same classical label as the coherent kick. The existing propagation results apply to both and to the vacuum.

Alternatively choose \(r\) uniformly between \(0\) and \(p\), and denote this ensemble by \(\omega_h\). `signed` compares the coherent endpoint contrast for **every contraction** \(B\) to \((ap/h)\operatorname{Im}\omega_h([Y_h,B])\) with error at most \(2|p|C\sqrt h\). `signed_limit` gives the signed limit \(d(t)\) for \(B=R_h(t)\), uniformly. `fixed_witness` produces a pure intermediate packet realizing the same imaginary part at any single query. Its intermediate momentum may depend on the time. `obstruction` also covers a perturbed initial meter \(X\) and a contraction \(B\) commuting with \(X\). The two later expectation errors on \(\Omega,\psi_h(p)\), plus \(2a|p|\,\|Y_h-X\|/h\), must total at least \(|d(t)|-\delta\).

**Scope.** These estimates use the marked, reduced anti-Wick dynamics with its specified clip, width, time coordinate and wave bounds. Equal-time geometry alone is insufficient to test them. The pulse strength in the exponent grows like \(1/h\), and the coherent displacement grows like \(1/\sqrt h\). The quantitative approximation of the pulse is explicit. The remaining semiclassical propagation error is a uniform limit with no asserted power rate. The result excludes exact commutation for the indicated reduced readings at fixed nonzero times for sufficiently small \(h\). It does not exclude other quantizations, indirect noisy measurements, or commuting approximations with uncontrolled initial discrepancy.
