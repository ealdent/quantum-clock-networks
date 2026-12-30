# A common analytic chart for finitely many active gravitational modes

Take a finite set `S` of sites, each a forward nonzero lattice vector and one TT polarization. Retain both real quadratures at each site. Use vacuum Einstein gravity on the flat reference three-torus, cosmological constant \(3c^2/16\), \(c\ne0\). Write \(s\) for the central log scale, \(d=(r,x,p)\) for variable data, \(a=e^r\), and \(\lambda=-c/4\). Spatial integration below means normalized torus average.

## What the existence theorem gives

`ADM.Quantum.LatticeChart.chart_exists S s hc` constructs a single `Chart S s c`. For that chart there is a common \(t>0\). The open set `Inside s u.t d` requires

\[
  |e^{-r}-e^{-s}|<t,\qquad |x_{ib}|<t,\quad |p_{ib}|<t
\]

for each site \(i\) and quadrature \(b\). Let \(F\) synthesize the normalized real Fourier tensors. The actual fields are

\[
 q=a^2(\delta+F(x)),\qquad
 P=a^{-2}F(p)+Z(d),\qquad
 \pi=c\,dV(q)+P.
\]

Here \(dV(q)^{ij}=\tfrac12\sqrt{\det q}\,q^{ij}\). The metric is positive definite. `Chart.complement` makes \(Z\) symmetric and orthogonal in flat average to **every smooth flat TT tensor**, including homogeneous trace-free tensors. `Chart.zero_Z`, `Chart.zero_P` and `Chart.zero_H` hold at every homogeneous slice inside. `Chart.decode_data` and `Chart.injective` recover these coordinates from \(q,\pi\) at fixed branch \(c\). The trace of the metric determines \(a^2\). TT projections recover \(x\) and the rescaled \(p\).

`Chart.energy` and `Chart.normal` give the exact Hamiltonian constraint pointwise and for every smooth lapse, even for nonneutral data. `Chart.flux` evaluates the full spatial constraint density, and `Chart.shift` gives its smearing with every smooth vector field. Only a constant vector remains,

\[
 Q_j=\sum_{i\in S} k_{ij}
     (x_{i0}p_{i1}-x_{i1}p_{i0}).
\]

`Chart.vacuum_iff` proves that the full vacuum constraints hold precisely when \(Q=0\). `Chart.orbit_Z`, `Chart.orbit_P` and `Chart.invariant_on` prove translation covariance of the correction and momentum, and invariance of the Hamiltonian wherever both inputs lie in the chart. The box need not be invariant under finite rotations of the quadratures.

## Why the joint dependence holds

The construction solves for a **function of all the angle parameters at once**. Each independent component of \(x,p,e^{-r}-e^{-s}\) is written as \(t\sin\theta_i\). The inverse uses the ordinary arcsine on the open interval. For the unscaled metric \(q_0=\delta+F(x)\) the solved scalar equation is

\[
 q_0:P=\frac{2e^{-r}}c\left[
 \frac{\mathrm{kin}(q_0,P,P)}{\sqrt{\det q_0}}
 -\sqrt{\det q_0}\,R(q_0)\right].
\]

The projected momentum equation keeps the spatially varying part of the flux. Its linearization together with the scalar equation is flat divergence and trace on the TT complement.

* `LatticeChartBase` through `LatticeChartComplete` use real sine records with phase \(n(\theta)+k\cdot y+\beta\). The summability cost is \(\sum |A|\exp(\|n\|+|k|_1)\). Multiplication is controlled by the addition formula, and a weaker cost permits one spatial derivative.
* `LatticeChartInverse` solves the trace and centered divergence equations using the Fourier inverse, with bound 400 into the strong cost. The factor gained on nonzero frequencies compensates for the divergence derivative. `LatticeChartTransport` supplies translation of the ADM equations and uniqueness on the flat TT complement. Matching data related by translation are linked through every correction step.
* `LatticeChartRates`, `LatticeChartSolve`, `LatticeChartBox` and `LatticeChartDomain` establish the contraction with actual inverse metric, volume, curvature and momentum. The result is an exact field, with no finite cutoff on the correction frequencies.
* `Series.analytic` in `LatticeChartAnalytic` constructs the real power series by summing multilinear coefficients. Absolute convergence permits interchanging the Fourier and Taylor series for increments of norm less than one in angle and spatial variables. After the arcsine substitution, `Chart.analytic_q`, `Chart.analytic_P`, `Chart.analytic_Z` and `Chart.analytic_W` give joint real analyticity of the entries in \((d,y)\). `Chart.analytic_at` gives real analyticity of the integrated Hamiltonian in \(d\). The unit radius applies before substitution.

## Canonical form and the first interactions

`Chart.has_tangent` checks the metric derivative on arbitrary joint directions. `Chart.canonical` gives the pulled-back ADM one-form

\[
  \langle\pi,dq\rangle
    =c\,dV+\sum_{ib}p_{ib}\,dx_{ib}-\lambda^{-1}H\,dr,\qquad
  H=\frac c2\left(\sum_{ib}p_{ib}x_{ib}+a^2\langle\mathrm{tr}_\delta Z\rangle\right).
\]

The exact form \(c\,dV\) can be subtracted. Thus \(H/\lambda\) generates the pulled-back canonical equations in \(r\), or \(H\) in the rescaled parameter \(\tau=r/\lambda\). `Chart.rescaled` identifies \(H\) with the rescaled integral of the shifted kinetic energy minus the integrated scalar curvature. No nonzero lapse is solved for in making this identification.

For **the same chart**, every interior homogeneous scale \(r\), and arbitrary directions \(x,p\), `Chart.quadratic_limit` and `Chart.cubic_limit` prove the two-sided expansion
\[
 H(r,\epsilon x,\epsilon p)=\epsilon^2 H_2+\epsilon^3 H_3+o(\epsilon^3),\qquad
 H_2=a^{-3}\sum_{ib}p_{ib}^2+\frac a4\sum_{ib}|k_i|^2 x_{ib}^2 .
\]
Set \(h=F(x)\) and \(k=a^{-2}F(p)\). Then
\[
 H_3=a\big[\langle k:(hk+kh)\rangle-\mathrm{curvatureCubic}(h)\big],
\]
with `LatticeReduced.curvatureCubic` the explicit contracted connection expression. `Chart.deSitter_limit` uses the existing oscillator energy at \(r=\lambda\tau\).

The proof of `Chart.ray_jets` differentiates the actual scalar equation and uses quadratically small residual flux to show \(P'(0)\) is TT. Flat TT orthogonality then forces \(P'(0)=k\). A Cauchy mean value argument applied to every spatial derivative removes the singularity of \(P/\epsilon\) in `LatticeChartSecant` and `LatticeChartSecond`. Its derivative pairs to zero with \(k\) by `Chart.flat_component`, eliminating the unknown correction from the cubic kinetic coefficient.

## Linearization of the exact canonical vector field

`Chart.hessian` in `LatticeChartLinearHessian` identifies the actual Fréchet Hessian at \(d=(r,0,0)\). For \(v=(0,x,p)\) and \(w=(0,y,q)\),

\[
 D^2 H(d)[v,w]
  = \sum_{ib}\left(2a^{-3}p_{ib}q_{ib}
       +\frac{a|k_i|^2}{2}x_{ib}y_{ib}\right).
\]

`second_limit` uses Cauchy's mean value theorem to link the radial limit to the Fréchet Hessian. Symmetry and polarization determine all mixed pairs of active directions. `Chart.mixed_zero` shows that an additional scale variation in \(v\) does not contribute.

`Chart.stationary` says the vector field at homogeneous data is \((1,0,0)\) in log scale. `Chart.linearization` in `LatticeChartLinearFlow` gives the differential of the **nonlinear** vector field at that point on arbitrary input \(w=(b,x,p)\). Its scale component is zero and its active components at each site and quadrature are

\[
  \left(2\kappa a^{-3}p,\;-\kappa a |k|^2 x/2\right).
\]

For \(\kappa=-4/c\), \(r=\lambda\tau\), the factor \(\lambda\) from the chain rule cancels \(\kappa\). `Chart.modes` in `LatticeChartLinearModes` applies the linearization to the actual `HJ.Flow.DeSitter.Mode` functions, which obey
\[
  \frac{dx}{d\tau}=2a^{-3}p,\qquad \frac{dp}{d\tau}=-a|k|^2x/2.
\]
`modes_exist` covers every finite assignment of initial coordinates and momenta at any finite reference time. `trajectory_transfer` identifies their raw transfer in coordinates \((x,2p/|k|)\). `trajectory_charge` shows conservation of the residual charges by a Wronskian in the two quadratures. The link to the nonlinear chart requires the reference slice to be inside the chart. The chart determines the oscillator Hamiltonian. These statements concern the variational equation of the vector field. Differentiability of the nonlinear solution map with respect to initial data is a separate issue.

## Scope

The chart embeds finitely many free TT coordinates in fields satisfying the nonlinear constraints on the zero-charge locus. It gives no open parametrization of all solutions in a function-space topology. It does not quotient the residual translations, prove a uniform radius with growing `S`, or show the finite family is preserved by unrestricted Einstein spacetime evolution. A Hamiltonian flow of the pulled-back action is a finite-dimensional result. Quantization and physical time measurements require further input.
