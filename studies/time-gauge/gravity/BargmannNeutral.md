# Neutral evolution in the full occupation cutoff

Import `BargmannNeutral`. All declarations below are in
`ADM.Quantum.Bargmann.Model`. Fix a model `A` on a finite type `ι` with
decidable equality, a cutoff `n` and any reference time $s\in\mathbb R$.

## Statement

Let $B_n$ contain every multiset $p$ of modes with $|p|\le n$, put
$c(p)=A.\mathrm{charge}(p)\in\mathbb R^3$, and write $B_n^0$ for the
columns with $c(p)=0$. On $\ell^2(B_n)$ set
\[
  H_n(t)_{pq}=A.H(t,p,q),\qquad
  (Q_i x)_p=c_i(p)x_p,\qquad
  (D(u)x)_p=e^{\,\mathrm i\,u\cdot c(p)}x_p .
\]
Zero extension $J_n$ from $\ell^2(B_n^0)$ carries the neutral solution space
unitarily onto
\[
 \left\{\Psi:
   \mathrm i\,\Psi'(t)=A.\mathrm{rate}\,H_n(t)\Psi(t)\ \text{for every }t,
   \quad Q_i\Psi(s)=0\ \text{for all three }i
 \right\}.
\]
The norm is the physical norm, equivalently the norm on any time slice.
The charge test at $s$ is equivalent to the test at every time, and to
$D(u)\Psi(s)=\Psi(s)$ for every $u\in\mathbb R^3$. For an arbitrary
differentiable history the differential equation is still required.

- `neutralPhysicalEquiv` has type
  `A.Physical n ≃ₗᵢ[ℂ] A.physicalKernel n`. Its value at $t$ is
  $J_n\psi(t)$ by `neutralPhysicalEquiv_apply`.
- `simultaneous_iff` starts on the original domain `ScaleQuantum.histories`.
  The full differential constraint and the three tests at $s$ hold exactly
  when there is a **unique** neutral physical history whose zero extension
  agrees with the given history at every time.
- `kernelEval` identifies this joint kernel unitarily with `A.chargeKernel n`
  at any chosen time. `kernelU_kernelEval` transports those evaluations.

## Proof and dependencies

1. `BargmannNeutralSlice` imports `BargmannModel`. `fullWindow`
   uses entry smoothness and Hermiticity on the whole real line.
   `zeroExtend` preserves the norm by summing over the included columns.
   The commuting symmetric operators `chargeOp` all send a vector to zero
   exactly when its charged amplitudes vanish. `range_zeroExtend` and `neutralSliceEquiv`
   identify the resulting subspace.
2. `BargmannNeutralDynamics` uses `A.sector` to eliminate charged rows
   coupled to neutral columns. `generator_zeroExtend` intertwines the
   generators. Uniqueness of the full equation gives `fullU_zeroExtend`,
   \[
     U_n(r,s)J_n=J_n U_n^0(r,s).
   \]
   Every multiplier depending only on $c(p)$ commutes with transport.
   `fullU_sector` gives the selection rule for propagator entries.
   `kernelU` restricts the full propagator with reverse transport as inverse,
   and `kernelU_neutralSliceEquiv` proves its unitary equivalence to `A.U`.
3. `BargmannNeutralGauge` proves the unitary group law and equivariance of
   $D(u)$, also on full solutions. If $c_j(p)\ne 0$, the parameter with
   $u_j=\pi/c_j(p)$ and other components zero gives phase $-1$ on $p$.
   Thus the common fixed vectors have zero amplitude there
   (`chargeKernel_iff_fixed`).
4. `BargmannNeutral` takes three kernels inside `FullPhysical`, which
   already enforces the differential constraint. `physicalCharge_apply`
   gives the diagonal action at every time. `mem_physicalKernel`,
   `physicalKernel_all`, `physicalKernel_fixed_at` and `physicalKernel_fixed`
   give the equivalent tests. `range_extendPhysical` proves surjectivity
   by recovering neutral initial data and using injectivity of full evaluation.

These results are exact at each finite cutoff. They use real charges and
the model's entry selection rule. A torus action would require a
periodicity argument. No infinite-cutoff limit is asserted.
