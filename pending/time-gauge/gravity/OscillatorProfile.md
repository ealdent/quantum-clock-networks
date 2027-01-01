# Local clock profiles in the oscillator representation

Import `OscillatorProfile` and open `ADM.Quantum.HalfFock.Oscillator.Profile`.
The notation \(m=\omega\), \(c=\lambda\) distinguishes the oscillator frequency
from the signed clock speed. For the positive-frequency branch take \(m>0\).
The local equation requires \(c\ne0\). The rigidity and period results only
need \(m\ne0\), \(c\ne0\). The clock and reference are positive smooth
real profiles on the connected three-torus.

## Input and scope

The starting point is the completed Gaussian representation in
`ResponseOscillator`, including its common polynomial core, half-density
Lie generator \(D_X\), number operators \(N_L\), and the commuting local
unitaries. We take the limiting constraint in the following form, where
\(H_m(L)=mN_L\) and \(r\) is an arbitrary smooth direction.

\[
 -i c\,\partial_\sigma[r]\Psi + H_m(r/\sigma)\Psi=0.
\]

The derivation of this constraint from any gravitational scaling or phase
subtraction belongs to the upstream model. No relation between the parameters
and a cosmological constant is assumed here. All formulas for readings
refer to positive profiles. The Lean functions for logarithm and division
are totalized away from that cone only to write derivatives along lines.

## Integrating every direction

Set \(T(\sigma_0,\sigma)=c^{-1}(\log\sigma-\log\sigma_0)\) pointwise.
The propagator is

\[
 U_{\sigma_0,\sigma}=\mathrm{evolve}\bigl(m,-T(\sigma_0,\sigma)\bigr).
\]

`evolve_line` and `evolve_inverse_line` fix the signs. The original
Heisenberg action has derivative \(+iH_m(L)\) at zero. Its inverse has
derivative \(-iH_m(L)\). `state_chain` proves exact endpoint composition on
the entire Hilbert space. `state_core` identifies its action on the common
polynomial domain. `state_equation` proves the displayed equation there
with a strong Hilbert derivative.

For curves \(\sigma_0(s),\sigma(s)\) of smooth profiles with jointly
continuous filled first differences, `state_pair_derivative` gives the
strong derivative at zero on each polynomial vector as

\[
 -\frac{i}{c} H_m\left(\frac{\dot\sigma}{\sigma}
           -\frac{\dot\sigma_0}{\sigma_0}\right)U_{\sigma_0,\sigma}\psi .
\]

The proof controls the Gaussian pairing of moving creation words by
uniform control on a compact periodic cell. The filled quotient of each
word is another continuous finite family. The scalar divided-difference
chain rule applies to sine, cosine, and the logarithm near a positive
profile. No operator norm bound on \(H_m(L)\) is required.

`Solution` tests the equation against each fixed polynomial and imposes
local norm boundedness along affine lines. Every initial Hilbert vector
gives a solution (`state_solution`). Conversely `Solution.propagate` proves
that every solution is this propagator on the positive cone, hence
`Solution.unique`, `Solution.norm` and `Solution.strong`. A moving test
evolved by the same propagator has constant pairing with a solution on
each segment. Local bounds absorb the error in the test's difference
quotient. Norm continuity of an unknown solution follows as a result.

## The spatial condition distinguishes fixed and transforming references

For half-density transport \(A_X f=X\cdot\partial f+\frac12 f\,\mathrm{div}X\),
`dir_elapsed` cancels both divergence terms when **both** readings transform.
`state_covariant` gives the strong variation
\(-i(D_XU-UD_X)\) on the common core. These are infinitesimal spatial
statements for each smooth \(X\).

If only the final profile transforms and no further sector contributes,
the condition at a section is \(D_X\Psi=i\partial_\sigma[A_X\sigma]\Psi\).
Using the local equation leaves the test operator

\[
 R_X(\sigma)=D_X-c^{-1}H_m(A_X\sigma/\sigma).
\]

`spatial_intertwine` conjugates these tests between sections.
`Fixed.classification` proves for every complex-linear map \(J\) from
the polynomial core to **any** complex vector space,

\[
  \bigl(\forall X,p,\ J(R_X(\sigma)p)=0\bigr)
  \iff \bigl(\forall p,\ Jp=\langle1,p\rangle\,J1\bigr).
\]

`Fixed.span_eq_ker` identifies the algebraic span with the kernel of
the vacuum coefficient. This uses neither positivity nor continuity.
`Solution.joint_iff` then proves that even imposing the spatial condition
at one positive section leaves exactly the constant multiples of the
vacuum among weak Hilbert solutions. `vacuum_solution` supplies existence.

The critical finite argument works at \(\sigma=1\), where the test is
\(D_X-aN_{\mathrm{div}X}\) with \(a=m/(2c)\). Its action on creation
labels is the complex density action with weight \(w=\frac12+ia\).
Put \(z=e^{ix_1}\) on one coordinate circle and write \(C[f]\) for
creation, extended complex-linearly in its label. For \(k\ge0\) define

\[
 M_{k,n}=J\big(C[z^{-k}]\,C[z]^k\,C[1]^n1\big).
\]

Act with the negative Fourier generator of frequency \(k+1\) on
\(C[z]^{k+1}C[1]^n1\). The two commutators in
`Fixed.shift_plus` and `Fixed.shift_zero_mode` give

\[
 (k+1)((k+1)w-1)M_{k,n}
       + n(k+1)w M_{k+1,n-1}=0,
\]

with the second term absent for \(n=0\). Since \(a\ne0\), the first
coefficient is never zero. Induction gives all \(M_{k,n}=0\), including
all positive powers of the constant creation mode. Invariance with an
extra constant creation removes partial derivative insertions. The
algebraic torus mean identity and induction on particle number remove
all remaining smooth labels. No infinite Fourier expansion is used.

## A transforming reference and an operational distinction

With an independent transforming reference argument the following
unnormalized packet has a vacuum and a one-particle component.

\[
 \Phi(\sigma_0,\sigma)=U_{\sigma_0,\sigma}
       (1+\mathrm{field}(\sigma_0)),\qquad
 \|\Phi\|^2=1+\mathrm{avg}(\sigma_0^2).
\]

`packet_solution` holds for every fixed positive initial reference.
`packet_covariant` gives derivative \(-iD_X\Phi\) when both endpoints
transform. The reference variation also acts on the initial excitation.
This extra term is essential. A gravitational interpretation must supply
a covariantly transforming reference and show that it is held fixed by
the clock variation. The theorem by itself introduces no independent
gravitational degree of freedom.

For each smooth real test \(f\), use the four probes
\(v_z=1+z\,\mathrm{field}(f)\) with \(z=1,-1,i,-i\).
`Readout.projector` is the bounded symmetric idempotent onto a probe.
`Readout.readings` gives the Born probability
\(\left|\langle v_z,\Phi\rangle\right|^2/(\|v_z\|^2\|\Phi\|^2)\).
`Readout.readings_covariant` proves zero first spatial variation when
probe, reference and final profile all transform. Differences of the
calibrated probabilities recover the two quadratures exactly. With
\(\theta=-mT\), `Readout.phase_reading` gives the complex amplitude

\[
 \mathrm{avg}(f\sigma_0\cos\theta)
      +i\,\mathrm{avg}(f\sigma_0\sin\theta).
\]

`Readout.complete` identifies agreement of all these probabilities for
two profiles with a trivial relative propagator on **every** Hilbert
vector. `Readout.ambiguity` proves the exact remaining ambiguity

\[
 \mathrm{Same}(\sigma,\tau)
 \iff \exists n\in\mathbb Z,\quad
      \tau=\exp(2\pi n c/m)\,\sigma .
\]

The integer is common to all points. If a smooth phase has cosine one,
its sine vanishes. Differentiating this sine kills every spatial
derivative of the phase, forcing constancy on the torus. A common
point value or common average of the two profiles removes the ambiguity
(`Readout.anchored` and `Readout.normalized`).

The identification theorem compares exact probabilities over arbitrary
smooth test labels, four settings per label. It does not promise exact
reconstruction from a finite set of observations or discrimination in
one shot. These are conditional measurements in the limiting oscillator
model. Full ADM observables and any finite gravitational corrections
require additional work.
