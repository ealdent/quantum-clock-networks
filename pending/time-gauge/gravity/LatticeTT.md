# Tensor modes on the full integer lattice

The flat gravitational Chern–Simons Hessian has both signs on every nonzero Fourier ray. Its square has a unique nonnegative linear square root on the algebraic span of real transverse trace-free (TT) modes. That operator multiplies both polarizations by \(|p|^3\). The real diagonal measurements of the infinite tensor form rule out a finite differential realization even when the extension parameter is nonzero.

Use the namespace `ADM.Quantum.LatticeTT`. Import `LatticeTTBasis`, `LatticeTTSymbol`, `LatticeTTAbsolute` and `LatticeTTResponse` for the complete results. The last module uses `TensorFormHelicity` for the infinite form.

## Modes and the projection

Use the flat unit metric, zero background scalar and real fields on the torus with coordinate period \(2\pi\) and normalized average. For \(p\in\mathbb Z^3\setminus\{0\}\) and \(r\in\mathbb R\), the smooth mode `mode p A r` is
\[
  v_{p,A,r}=(A\sin(p\cdot x+r),0).
\]
`TT p A` requires \(A=A^\mathsf T\), \(\operatorname{tr}A=0\) and \(p^\mathsf T A=0\). The quarter-period phase is cosine. With \(A:B=\sum_{ij}A_{ij}B_{ij}\), `pairing_mode` gives
\[
  \langle v_{p,A,r},v_{p,B,s}\rangle=(A:B)\cos(r-s)/2.
\]
`pairing_other` gives zero for \(q\ne\pm p\). Thus \(A:A=2\) gives a unit standing mode, counting both entries of an off-diagonal polarization. Opposite wavevectors describe the same real Fourier plane.

For a symmetric matrix \(A\), set
\[
  \ell=p^\mathsf T A p/|p|^2,\qquad \tau=(\operatorname{tr}A-\ell)/2,\qquad
  u=\frac{Ap-(\ell+\tau)p/2}{|p|^2}.
\]
`projectTT` subtracts \(p\otimes u+u\otimes p+\tau\delta\). This is an orthogonal projection by `projected`, `fixed`, `test_project` and `self_adjoint`. The longitudinal term times the sine is the infinitesimal shift for \(X=-u\cos(p\cdot x+r)\). `projection_criterion` identifies the kernel even when shifts and pure traces may be arbitrary smooth fields. `shift_zero` and `trace_zero` test the TT mode against all these variations. Separating the trace sector here makes no claim that general conformal changes are ADM gauge transformations.

`basis hp` provides two real polarizations `pol p i`, \(i\in\{0,1\}\), identical at \(p\) and \(-p\). `two_coordinates` proves two entries determine a TT matrix by pivoting on a nonzero component of \(p\). `pol_pair`, `pol_expand`, `project_expand` and `pol_parseval` give
\[
  A_i:A_j=2\delta_{ij},\qquad
  \Pi_{\mathrm{TT}}A=\sum_{i=0}^1 (A_i:A)A_i/2.
\]
No continuity in direction is required of the basis.

## Actual ADM and Chern variations

Write \(U''\) for the unit-lapse Hessian of the integrated curvature and scalar-gradient potential, \(C''\) for the Hessian of the gravitational Chern–Simons label, and \(J_p A\) for columnwise cross product by \(p\). With \(v=v_{p,A,r}\), `potential_hessian`, `kernel_mode` and `chern_hessian` prove the full field equalities
\[
  U''v=|p|^2v/2,\qquad A_{\rm kin}v=v,\qquad
  C''v=-|p|^2 v_{p,J_p A,r+\pi/2}.
\]
These use the existing differentiated ADM and Chern densities. `turn_twice` gives \(J_p^2 A=-|p|^2A\) on TT fields. For \(e=\pm1\), `helicity_eigen` finds eigenvalue \(e|p|^3\) on
\(v_{p,A,r}-e\,v_{p,J_p A/|p|,r+\pi/2}\).

The [classical symbol calculation](HJ-TENSOR-SYMBOL.md) extends to arbitrary \(p,A,r\). Write \(a=e^{s/2}\). The scaled coordinate direction is \(a^2v\) and `dual` is \(a^{-2}v\). For a unit mode, `canonical` gives their canonical alternating form after the exact momentum shift. With \(c^2=16\Lambda/3\), `symbol_limit` proves the two-sided limit of `movingADM` divided by the squared perturbation amplitude. For coordinate \(x\) and momentum \(P\) it is
\[
 a^{-3}P^2 + a|p|^2x^2/4 .
\]
This is the symbol after compensating for the background drift. `kinetic_mixed` and `hessian_mixed` retain cross-mode contractions.

## Positive square root

`modeSpace` is the algebraic span inside the actual space of smooth fields. `spectral` constructs any real radial multiplier there by testing all standing modes. Its result is independent of a sum representation. `absolute` is the symmetric, strictly positive multiplier \(Bv=|p|^3v\). On this span `absolute_square`, `absolute_adm` and `absolute_pairing` give
\[
  B^2=(C'')^2=8(U'')^3,\qquad
  \big(\Gamma_1(C,C)\big)''=2B^2 .
\]
The factor two comes from differentiating both momenta in the kinetic self-pairing.

`absolute_unique` requires only a real linear endomorphism \(D\) of this span with \(\langle Dx,x\rangle\ge0\) and \(D^2=(C'')^2\). For a standing mode \(v\), \((D-|p|^3)v\) would have eigenvalue \(-|p|^3\) if nonzero. Positivity excludes this, hence \(D=B\) on the span. The square and positivity requirements are substantive inputs. This does not derive a choice of boundary state from the constraints alone.

## Direct nonlocality of the measured form

`absolute_nonlocal` rules out equality of quadratic measurements with a finite linear differential operator having smooth, possibly spatially variable coefficients. The [finite-jet argument](LocalHessian.md) gives a polynomial in \(k^2\) for the sum over sine and cosine along \(kp\). The target sum is \(2k^3|p|^3\) for a unit mode.

`response_ray` and `integrated_ray` test the real part of the actual infinite `TensorForm.response z`, for every \(\Re z\ge0\). Only two quadratures of one unit TT polarization on one lattice ray are needed. A finite differential Hessian matching \(c\) times that response must give a polynomial \(P\) satisfying
\[
 P(k^2)\big[(1+ak)^2+(bk)^2\big]=2c|p|^3 k^3(1+ak),\qquad
 a+ib=|p|z
\]
for every positive integer \(k\). The cleared identity extends polynomially to all real \(k\). Comparing \(k\) and \(-k\) at \(k=1,2\) forces \(c=0\). This includes actual second variations along admissible lines for any integrated local label. The proof needs no cover or Weyl hypothesis once the measured responses are specified.

These statements exclude constant metric modes. The square-root uniqueness concerns finite sums. The comparison with the infinite form uses its proved measurements on individual modes. No global state, probability law or nonlinear time evolution follows from these flat-background identities.
