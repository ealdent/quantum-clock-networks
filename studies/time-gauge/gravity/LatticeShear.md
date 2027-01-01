# The finite chart misses an Einstein shear equation

The input is `u : LatticeChart.Chart S 0 c` for a finite set `S` of polarized nonzero sites and \(c\ne0\). Choose any site \(i\in S\) with wave vector \(k\), either real quadrature \(b\), and the unit momentum coordinate \(p=\mathrm{unitCoord}(i,b)\). Write \(d_t=(0,0,tp)\), \(A=F(p)\), \(P_t=\pi_t-c\,dV(q_t)\), and \(\langle\cdot\rangle\) for normalized spatial average. Here \(t\) varies the **amplitude** of initial data. The Hamiltonian evolution parameter is separate.

For all sufficiently small nonzero amplitudes, \(q_t=\delta\) and these are exact vacuum initial data at cosmological constant \(3c^2/16\). Yet there is no path in the chart satisfying even the homogeneous shear component of the Einstein momentum equation at this datum for any smooth nonzero lapse of one sign, regardless of shift. A second version covers lapses of varying sign that converge in spatial mean square to any nonzero constant as \(t\to0\).

## The test against the actual ADM generator

`LatticeShearNormal` uses \(\theta=\delta-3kk^\mathsf{T}/|k|^2\), or any trace-free transverse trigonometric test for the derivative formula. The canonical change \(\pi=P+c\,dV(q)\) adds an exact differential \(c\,dV\) to the Liouville form. The fixed-\(P\) Hamiltonian derivative therefore tests the equation for the shifted momentum. In `generator`, both original ADM constraints are evaluated on \(q\) and \(\pi\). The lapse and shift are fixed during this metric variation, even if chosen differently at different initial data. `force` is minus a genuine derivative on the positive metric path \(q(\eta)=\delta+\eta\theta\).

Using the exact shifted scalar density
\[
 \frac{\operatorname{kin}(q,P,P)}{v}-v R-\frac c2\,q:P ,
\]
`density_jet` and `generator_derivative` give
\[
 \mathcal{F}_\theta(P,N,X)=
 -\left\langle N\left[2\theta:P^2
        -(\operatorname{tr}P)(\theta:P)-\frac c2\,\theta:P\right]\right\rangle
 -\langle P:\mathcal L_X\theta\rangle.
\]
Here \(P^2\) is matrix multiplication in the flat frame. The determinant derivative and scalar-curvature derivative vanish at flat data in this direction. `flat_div` proves \(\partial_i P_t^{ij}=0\) exactly. By integration by parts, `Probe.flux_zero` and `flat_force` eliminate the entire shift term for any constant shear, without smallness or bounds on the shift.

`chart_momentum`, `reading_zero` and `chart_deriv` show that \(\langle\theta:P\rangle\) is identically zero on the whole chart for every constant trace-free symmetric \(\theta\). The finite TT inputs have zero mean. The nonlinear correction is orthogonal to every smooth TT tensor, including the omitted homogeneous ones. Consequently the derivative of this reading along every path in the chart is zero.

## A pointwise identity from the translation stabilizer

`Planar k p` requires \(k^\mathsf{T}A=0\) and invariance of \(A\) under all translations perpendicular to \(k\). `unit_planar` and `unit_norm` verify this for the actual lattice modes and give \(\langle A:A\rangle=1\).

The chart respects translations, so the stabilizer of \(A\) also fixes \(P_t\). `axis_rule` differentiates this symmetry to obtain \(k_i\partial_j P_t=k_j\partial_i P_t\). Divergence freedom then gives
\[
 \partial_a \sum_i k_i P_t^{ij}=k_a\sum_i\partial_i P_t^{ij}=0 .
\]
`invariant_longitudinal` concludes that \(k^\mathsf{T}P_t k\) is spatially constant. Combining with the missing mean shear gives
\[
 \theta:P_t=\operatorname{tr}P_t-\langle\operatorname{tr}P_t\rangle .
\]
In `flat_trace` the scalar constraint is precisely
\((c/2)\operatorname{tr}P_t=K(P_t)\), with \(K(B)=B:B-\frac12(\operatorname{tr}B)^2\).
Therefore `on_shell` and `response_eq` give an **exact** factorization. Put \(B_t=P_t/t\) for \(t\ne0\), with \(B_0=A\) from the existing chart tangent theorem. Then
\[
 \mathcal{F}_\theta(P_t,N,X)=-t^2\langle N\,J_t\rangle,
 \quad J_t=2\theta:B_t^2-(\operatorname{tr}B_t)(\theta:B_t)
              -K(B_t)+\langle K(B_t)\rangle .
\]
The normalized integrand is jointly continuous at every point of the central slice by `integrand_joint`. Since \(\theta A=A\) and \(A\) is traceless, `integrand_zero` gives
\[
 J_0=A:A+\langle A:A\rangle=A:A+1 .
\]

## Consequences

* `strict_pressure` gives \(J_t>1/2\) everywhere on the torus for all sufficiently small amplitudes. `positive_lapse` gives \(\mathcal F_\theta<-(t^2/2)\langle N\rangle<0\) for any nonnegative, nonzero lapse and arbitrary shift. `one_sign` covers either sign. The amplitude threshold is uniform in these smearings.
* `planar_limit` treats any planar profile and arbitrary spatial mean-square limit of the lapse. `force_limit` specializes to the chosen unit mode. If \(\langle(N_t-a)^2\rangle\to0\), then \(\mathcal F_\theta/t^2\to-2a\). This proof uses Cauchy–Schwarz. It needs no parameter differentiability and no bound on \(X_t\).
* `shear_equation_fails` converts nonzero response at one datum to the failure of a necessary weak Hamilton equation along any path through it. `no_path` combines this with the exact vacuum constraints and the mean-square criterion for \(a\ne0\).

The obstruction concerns the particular embedded finite chart and the specified lapse classes. It persists for every choice of active sites containing the tested wave, since homogeneous trace-free momentum is always excluded. It does not preclude the chart's own pulled-back Hamiltonian flow, prove that adding the homogeneous variables suffices, or by itself rule out all sign-changing lapses. Establishing a lapse consequence from metric tangency is a separate step.

[Metric tangency](LatticeGauge.md) completes that step and removes the lapse restrictions.
