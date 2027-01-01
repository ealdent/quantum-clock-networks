# Vacuum size of the clipped de Sitter energy

The results are in `ADM.Quantum.Osgood.Noise`. Fix the initial scale \(s\), clipping radius \(a>0\), and any positive shear width \(\rho\). The wave widths are all one. Write \(Z\) for the infinite Gaussian label with law `AntiWick.Infinite.law AllMode` and \(d_m(Z)\) for the full clipped datum at label scale \(m\). For \(0<m\le 1\),

\[
0\le \mathbb E\big[\operatorname{vacuumEnergy}(\operatorname{weaken}(d_m(Z)))\big]
\le C(s,a,\rho)\,m^{9/5}.
\]

With \(m=\sqrt h\) the bound is \(C(s,a,\rho)\,h^{9/10}\). The constant covers all modes simultaneously.

## Lean entry points

- `TorusFluctVac` exports `vacuum_size w frame hw ρ` with the existential constant. `vacuum_rate s w.pos frame hw ρ hm hm'` proves integrability and the bound with the explicit `vacuumConstant s a ρ`.
- `TorusFluctVacOperator` also exports `vacuum_planck w frame hw ρ hh hh'` for \(0<h\le 1\). `detector_vacuum D` identifies the neutral vacuum matrix element with the unweighted product integral.
- For `hF : OrbitMinimum T (costAt frame ρ w vacuumEnergy) F` and `ht : 0 ≤ T`, `vacuum_orbit_initial w frame hw ρ ht hF hh hh'` bounds `expect ((F 0).dilate (atPlanck frame h).unit).act vacuum` between zero and the same \(C h^{9/10}\). The upper bound tests the orbit minimum at zero shift. The lower bound uses an attaining shift and energy positivity. This statement concerns the initial time only.

## Proof

The singleton occupation in the identity matrix gives \(\mathbb E|Z_i|^2=1\). For either physical wave coefficient \(X_i\), contraction of the radial clip leaves
\(|X_i|\le m(|Z_L|+|Z_R|)\), while its cap gives \(|X_i|\le a e_i\), where \(e_i\) is the chart envelope. Thus the mean \(x_i=\mathbb E X_i^2\) obeys \(x_i\le4m^2\) and \(x_i\le a^2e_i^2\). Interpolating the two bounds on the mean gives

\[
x_i\le (4m^2)^{9/10}(a^2e_i^2)^{1/10}
=4^{9/10}a^{1/5}e_i^{1/5}m^{9/5}.
\]

For reuse at frequency-dependent widths, the Lean input bound allows one extra factor \(K_i\ge1\) in amplitude. It bounds the second moment by \(4m^2 K_i^2\) and also relaxes the deterministic cap to \(a^2 e_i^2 K_i^2\). Divide the moment by \(K_i^2\) before interpolating as above. The mass and stiffness weights cost at most another \(K_i^2\). The sum \(S=\sum_i K_i^4 e_i^{1/5}\) is finite by \(e_i\le e^{-K_i}\), the eighth-power exponential estimate, and summability of \(K_i^{-4}\). The deterministic cap supplies the summable majorant \(a^2 K_i^4 e_i^{1/5}\) for the exchange of sum and integral. This keeps the integration step independent of estimates on the means.

Put \(B=4^{9/10}a^{1/5}S\). The five shears contribute at most \(5 d^2m^2\) in each mass, with \(d=\sqrt2/\rho\) for position and \(d=\sqrt2\,\rho\) for momentum. Since \(m^2\le m^{9/5}\), one can take

\[
 C(s,a,\rho) = 5(\sqrt2/\rho)^2+2B
     +4e^{-4s}\big(5(\sqrt2\,\rho)^2+B\big).
\]

## Verification

Lean 4.24.0 checked the modules individually, in the order `TorusFluctVacMoment`, `TorusFluctVacModes`, `TorusFluctVacSum`, `TorusFluctVac`, `TorusFluctVacOperator`, starting from `TorusOrbitEnergy`. Each invocation used `--trust=0 -DwarningAsError=true -j2`. The 17 dependency reports list only `propext`, `Classical.choice`, and `Quot.sound`.
