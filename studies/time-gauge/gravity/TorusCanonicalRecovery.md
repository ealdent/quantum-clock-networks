# A clock read from two amplitudes of one curvature component

**Result.** Hold the initial scale, expansion branch and detector convention
fixed. A finite, stationary apparatus can recover the offset in log scale
from two complex transitions of a single smeared component of the linearized
Weyl tensor. The comparison is uniform across the vacuum chart window as
\(\hbar\downarrow0\). It works for either sign of the Hubble rate.

The proof uses the **nonlinear regulated clock** on physical
translation-neutral states. It calibrates a probe against the linearized
curvature of the de Sitter background. The probe and the state use a
spatial mark, a reference carrying momentum and a set of high frequencies
for calibration. The experiment does not realize a compactly supported
Dirac observable of unrestricted gravity. The inference recovers a
relational parameter already used to solve the reduced constraint.
Whether such a reduction exists without the chart is a separate question.

Import [TorusCanonicalRecovery](TorusCanonicalRecovery.lean). The namespace
is `ADM.Quantum.Osgood.Quadratic.Canonical`. Start with
`Spectrum.decode` and `Spectrum.robust` for the inference,
`Measurement.response` for the commutator, and `Apparatus.measurement`
for the actual construction.

## What is fixed

Use a chart `u : Atlas s c` with \(c\ne0\) and a window
`w : Window u a`, with \(|t|\le a\). The Hubble rate is \(H=-c/4\).
Choose positive shear widths ρ. [The carrier construction](TorusCanonicalEncode.md)
gives a neutral isometry \(J_R\) for each reserve level. An explicit
choice is `Fock.six` in [SliceWeylSix](SliceWeylSix.lean).
Choose a `Layout` by `layout_exists`, then choose an `Apparatus` by
`apparatus_exists`, with any fixed finite per-level cost function.


At \(h=\hbar\) the apparatus specifies a reserve and label list, calibration
degree, and disjoint auxiliary band. All grow on the **same schedule**
as \(h\downarrow0\). The schedule is independent of the readings,
the input and the bounded operation. It can make \(h\) times the
prescribed cost vanish. [The schedule proof](TorusCanonicalBank.md)
does not give explicit thresholds.

For a bounded operation \(B\) on radiative Fock space, `Apparatus.fixed`
constructs the neutral instrument
\[
 F_h(B)=\mathrm{detector}_{n,m}
   \big(\mathrm{carrierOp}_{R,L}(V B V^*)\big).
\]
Here \(V\) is the [traveling-mode phase correction](TorusCanonicalConvention.md).
The finite-support operator \(F_h(B)\) has norm at most \(\|B\|\)
and respects adjoints. It has no reading or matched-frame argument.
For each \(h\), read it at \(t\) by
\(P_t^h(B)=(X_t^h)^*F_h(B)X_t^h\) with `clockU`.
This differs from [changing the detector at each endpoint](TorusCanonicalResponse.md).

The input is the isometry
\(I_h=D_A(0)J_R V\).
For the set of readings \(t\), let
\[
 \tau(t)=(s+t)/H,\qquad
 \eta_t=-e^{-(s+t)}/H,\qquad z_t=\eta_t-\eta_0 .
\]
The theorem `Apparatus.value_limit` proves
\[
 \sup_{\beta,t,B,x}
 \left\|P_t^h(B)I_h x-I_h U(-z_t) B U(z_t)x\right\|\longrightarrow0
\]
for all matched frames β, all chart readings, any fixed bounded
strongly continuous compact family of operations, and any fixed
compact set of inputs. \(U\) is free massless radiative evolution.


`Measurement.words` proves the corresponding limit for **all** ordered
words of any prescribed bounded length. Each operation and reading can
be chosen independently. The ideal outputs of every suffix remain within
a compact set. The norm bounds on the factors then control accumulated
errors. `Runs.measurement` is a second implementation with explicit
endpoint calibration. The common results below apply to either.

## A geometric test

[The geometric calculation](TorusCanonicalTidal.md) fixes the origin
and the signs. `Measurement.state` uses \(I'_h=I_h U(\eta_0)\)
for states specified at absolute conformal time zero. For a profile
\(p\), component \(b\) and marked position \(y\), the installed field is
the [bounded particle compression](SliceWeylBounded.md)
\(B_{N,p,b}(0,y)\). `aligned_meter` yields the ideal output at
\(\eta_t\) on this input. The conformal field is dimensionless in this
convention. The corresponding perturbation in an orthonormal tetrad
has multiplier
\[
 \ell_h(t)=\frac{\sqrt h}{2e^{3(s+t)}}.
\]
Multiplying the two-field response by \(\ell_h(r)\ell_h(t)\) therefore
makes it order \(h\) at fixed readings. The nonzero order-one signal
below refers to the normalized fluctuation.

For \(x\) with at most \(n\) particles and \(n+2\le N\),
`Measurement.response` proves
\[
 [P_r^h(B_{N,p,b}(0,y)),P_t^h(B_{N,q,d}(0,z))] I'_h x
    = K_{p,q,b,d}(\eta_t-\eta_r,y-z) I'_h x+o(1),
\]
where `signal` uses exactly the Fourier sum of
[the Weyl commutator](SliceWeylLocal.md). No projection is inserted
between the operators. The error is uniform on compact input and
position sets and over both readings and all matched frames.


* `spacelike_limit` gives uniform decay to zero over all pairs satisfying
  the strict half-chord criterion
  \(\delta+\sigma+|\eta_t-\eta_r|/2<\max_j|\sin((y_j-z_j)/2)|\).
* `same_position` gives actual noncommutation at every sufficiently
  small positive \(h\) for each sufficiently close fixed pair of
  distinct readings at the same position. The threshold may depend on
  the separation. A common threshold works wherever the absolute
  ideal response exceeds a specified positive constant.

The result for these compressed fields has a particle margin. The
[full-space pulses](SliceWeylPulse.md) and their [exchange law](SliceWeylExchange.md)
give another approach to bounded probes.

## Why one component retains two readings of phase

Choose any allowed spatial profile and any component \(E_{ij}\) or
\(B_{ij}\). `two_lines` in [SliceWeylLines](SliceWeylLines.lean) uses
an axial wave of frequency 1 and the oblique wave \((1,1,0)\) of
frequency \(\sqrt2\). For the oblique wave **every** diagonal entry of
the transverse projector is positive. For the axial wave choose an
axis distinct from \(i,j\). The polarization sum and nonzero first
profile coefficient supply at least one nonvanishing polarization in
each case.

For one of those modes \(m\), divide the vacuum-to-one-graviton
transition by the known coefficient of the packet at zero conformal
time and the same position. `Line.trace_limit` gives convergence to
\(e^{i\omega_m\eta_t}\) uniformly in position on any compact set, even
at \(N=1\). The two encoded states are both translation-neutral.
Neither the underlying one-graviton ket nor the local field alone
would preserve this constraint without a reference.


## Decoding and error

Set \(k=e^{-s}/H\), \(M=2|k|e^a/\pi\). For the ideal pair
\(z_t=(e^{i\eta_t},e^{i\sqrt2\eta_t})\), `ideal_gain` proves
\[
 |t-r|\le A\|z_t-z_r\|_\infty,\qquad
 A=\frac{e^a\pi}{|k|}\left(1+M(4M+1)\right).
\]
Indeed let \(x=(\eta_t-\eta_r)/\pi\), and round \(x,\sqrt2x\)
to integers \(m,n\). Each rounding residual is at most half the
maximum phase discrepancy. If \(m\ne0\), then
\(|n^2-2m^2|\ge1\) by integer descent. Expanding the two square
errors gives \(1\le(4|x|+1)\|z_t-z_r\|_\infty\).
The case \(m=0\) uses the residual directly. `exp_gap` converts
conformal separation to log-scale separation. The constant is an
upper bound and can be large. The ideal curve is injective for all
real offsets, while uniform stability here requires a bounded window.

Choose any nearest fit on the ideal curve restricted to the window.
`decoder_exists` proves existence independently of the actual reading.
`robust` allows a measured pair with extra error \(d\) relative to the
actual two normalized transitions and a fit within \(e\) of optimal.
For each \(\epsilon>0\), all sufficiently small \(h>0\) give
\[
 |\widehat t-t|<A\big(2(\epsilon+d)+e\big).
\]
`decode` specializes to convergence of the nearest fit to the actual
amplitudes. These amplitudes are ensemble data. No simultaneous
single-shot phase measurement or phase precision independent of the
window follows.


## Relation to earlier work

[Hall](https://arxiv.org/abs/0803.3721) studies almost-periodic time
observables for discrete spectra, including the anisotropic oscillator.
[Chataignier, Höhn, Lock and Mele](https://arxiv.org/abs/2409.06479)
explain the restrictions on relational observables when a periodic
variable serves as a clock. Combining two incommensurate frequencies
in this chart avoids an exact repeated phase pair. This observation
alone cannot establish invariance under arbitrary refoliations.

The Consensus search also returned two closely named repository
preprints by Villa Thomas Emilio, one on a
[linearized Hopfion](https://consensus.app/papers/emilio-linearized-quantization-of-intrinsic-gravitational/w:17da5727-ece8-4d35-a0b9-55d1b3b99c1c/)
and another on [Taub curvature](https://consensus.app/papers/emilio-gravitational-curvature-as-a-quantum-clock-exact/w:d4e60290-9504-41aa-90da-80c906375faa/).
These are abstract-level leads only. Neither supplies a premise for the
toroidal construction or a basis for a priority claim.
