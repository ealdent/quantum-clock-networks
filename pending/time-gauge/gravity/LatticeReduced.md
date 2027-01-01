# Canonical tensor data and the cubic response on the exact constraint surface

Import `LatticeReduced` and open `ADM.Quantum.LatticeReduced`. This result is classical. It connects the [full nonlinear ADM initial data](LatticeExact.md) to the free de Sitter tensor oscillators and the [nonzero tilted Einstein triads](EinsteinRotated.md).

## Which solutions are covered

Fix \(c\ne0\), \(\Lambda=3c^2/16\), and any spatial length \(a=e^s>0\). Choose a finite set \(S\) of nonzero forward wavevectors with polarizations, including both real quadratures at each site. Write \(h=F_S(x)\), \(k=F_S(p)\) for the real tensor syntheses. Assume the [three translation charges](LatticeCharge.md) vanish. Let \(\langle A,B\rangle=\operatorname{avg}\sum_{ij} A_{ij} B_{ij}\), using the fixed coordinate average.

`scaled_pencil s hc hz` gives a `Solution s c S x p` with the following properties for small real perturbation amplitude \(t\).
\[
 q(t)=a^2(I+t h),\qquad P(t)=\pi(t)-c\,dV(q(t))
 =t a^{-2}k+t^2 Z(\arcsin(t/\delta)).
\]
Here \(V(q)=\operatorname{avg}\sqrt{\det q}\). The scalar and its momentum vanish. The Hamiltonian and momentum constraints hold pointwise, including all smeared tests. The family is smooth in amplitude and space. `scaled_iff` makes the translation test necessary and sufficient for such a smooth canonical tangent at any background size.

* `Normal.orth` and `Regular.normal` say every \(Z(u)\) is symmetric and orthogonal to every nonzero TT lattice mode, at every phase. This includes modes outside \(S\). `Solution.orthogonal` is the resulting exact TT projection of \(P\). The earlier existential theorem alone only recorded three mean tests. Here `regular_sum` and `Regular.complete` carry every TT pairing through both the harmonic and contraction sums. This produces a preferred family. Uniqueness among all possible nonlinear lifts is not established.
* `scaled_energy` uses the equation at \(q\) with parameter \(ac\) to solve the equation at \(a^2q\) with parameter \(c\), keeping the shifted \(P\) fixed. The energy density acquires a factor \(a\), and the momentum flux a factor \(a^2\). `pencil_extension` matches the physical tangent including the volume Hessian.

## Exact one-form and homogeneous term

For \(\delta q=a^2U+2\ell q\), \(\ell=\delta\log a\), and any finite TT test \(U\) from any set of sites, `Solution.pullback` proves
\[
 \langle\pi,\delta q\rangle
 =c\,dV_q(\delta q)+t\langle k,U\rangle+\ell\,P_s,\qquad
 P_s=2\langle P,q\rangle .
\]
`dVol_eq` identifies the differential by an actual derivative on configurations. `Solution.tangent_at` checks the direction along varying scale and comoving shape. For \(U=F_S(y)\), the wave pairing is exactly \(\sum_{i\in S,b=0,1}p_{ib}y_{ib}\).

Use the reference parameter \(\tau\) with \(d\log a/d\tau=-c/4\) from the homogeneous de Sitter characteristic. The conjugate Hamiltonian coefficient is \(H=(c/4)P_s\). `Solution.canonical`, `Solution.mean_correction` and `Solution.energy` give
\[
 \begin{aligned}
 H&=\frac c2 t^2\left(\langle k,h\rangle+
 a^2\operatorname{avg}\operatorname{tr}Z(\arcsin(t/\delta))\right)\\
 &=\operatorname{avg}\!\left[
  \frac{P^{ij}q_{ik}q_{jl}P^{kl}-(q_{ij}P^{ij})^2/2}{\sqrt{\det q}}
  -\sqrt{\det q}\,R(q)\right].
 \end{aligned}
\]
The trace term comes from solving the constraints. Dropping it would alter the generator. The scale parameter is the coordinate of this metric pencil, and its relation to proper time here is calibrated on the homogeneous background. The total volume of the perturbed metric need not be \(a^3\).

## Two-sided limits of this same coefficient

`Solution.factorization` writes \(H(t)=t^2f(t)\) with a differentiable factor at zero. `Solution.quadratic_limit`, `quadratic_eq` and `deSitter_limit` yield
\[
 f(0)=\sum_{i,b}\left[a^{-3}p_{ib}^2+
       \frac{a}{4}|\ell_i|^2 x_{ib}^2\right],
\]
where \(\ell_i\) is the integer wavevector. This is exactly the sum of the project's `HJ.Flow.DeSitter.energy` at \(s=(-c/4)\tau\). `quadratic_positive` and `Solution.nonzero` show that if any coordinate on \(S\) is excited, both \(H>0\) and \(cP_s>0\) hold on the exact solutions for all sufficiently small nonzero amplitudes.

`Solution.cubic_limit` proves a two-sided limit for \((H-t^2f(0))/t^3\). In the affine metric coordinates it equals
\[
 f'(0)=a^{-3}\langle k,hk+kh\rangle-a\,C_{\rm aff}(h).
\]
`curvatureCubic` is \(C_{\rm aff}\), the order-three coefficient of positive integrated curvature at \(I+t h\). `kinetic_differential` isolates the only possible lift dependence, proportional to \(\langle k,Z(0)\rangle\). Orthogonality sets this to zero. `curvature_derivative` computes the curvature coefficient directly from the connection.

### Relating the two coordinate conventions

Let \(\Pi\) denote flat TT projection onto \(S\), \(A(h)=\Pi(h^2/2)\), \(B(h,k)=\Pi((hk+kh)/2)\). The change written in mixed variables takes \(h_{\rm aff}=h+bA(h)\) and \(k_{\rm exp}=k+bB(h,k)\), where \(h\) and \(k\) denote exponential input shape and affine input momentum. `cotangent` proves the exact one-form identity for this quadratic coordinate map. `charge_change` proves equality of all three translation charges for the paired inputs. No inverse-map hypothesis is used.

Writing \(Q\) for the quadratic energy and \(C\) for the affine cubic, `exponential_cubic` proves
\[
 C(h,k)+Q(h+A,k-B)-Q(h,k)-Q(A,-B)
   =-a\,\mathrm{EinsteinVertex.cubic}(h).
\]
The projection is legitimate here because the flat curvature Hessian sends the active TT subspace to itself. `restrict_metricMixed` proves the required pairing identity. The displayed relation compares Taylor coefficients and does not presume joint regularity of nonlinear solutions for varying input data.

## An on-constraint cubic test

For any TT input \(d\), take a solution with zero comoving TT momentum. Its full canonical momentum still contains the volume covector and the nonlinear correction. Write \(H_d(t)\) for the scale coefficient on that pencil, and \(A_d\) for the active coefficients of \(F_S(d)^2/2\). `measured` uses three exact pencils,
\[
 M_d(t)=H_d(t)+t\,[H_{d+A_d}(t)-H_d(t)-H_{A_d}(t)].
\]
The correction measures precisely the quadratic-coordinate term above. The seven-term mixed difference of \(M\) on three waves, divided by \(t^3\), cancels the quadratic part. `seven_limit` gives \(-a\) times their Einstein vertex. For a physical triad \(g\), `scan_limit` gives the arbitrary-phase value \(-aV(g)\sin(\alpha+\beta-\gamma)\).

`exact_samples s hc n j hn` produces nonzero channels at \((3r,4r,5r)\), \(r=\sqrt{n^2+j^2}\), for every \(n\ge1,\ j\ge0\). For the all-cosine scan and all sufficiently small nonzero \(t\), all 21 listed inputs satisfy the vacuum constraints at once and
\[
 16\,\mathrm{scan}(t)^2 > (a\,697 r^2/100)^2 .
\]
The interval may depend on the triangle and the chosen solutions. The proof uses only finitely many inputs for each test. The word “measured” refers to a finite combination of classical canonical data. No operational quantum measurement model is assumed.

The proof establishes identities of one-forms on the indicated directions, existence for each prescribed first-order pair, and actual amplitude limits. It leaves open a smooth, jointly parameterized reduced phase-space chart, nonlinear spacetime evolution in this clock, and a quantization of the resulting dynamics.

[The joint nonlinear chart](LatticeDynamics.md) constructs and tests the common analytic family needed to go beyond these separate pencils.
