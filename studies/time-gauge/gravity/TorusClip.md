# Unitary evolution for one continuation of the Einstein Hamiltonian

The reduced [vacuum chart](TorusAtlas.md) contains the five homogeneous
shear pairs and every nonzero transverse traceless Fourier mode on the
three-torus. Fix its reference log scale \(s\) and branch \(c\ne0\), where
\(\Lambda=3c^2/16\). The clock \(r\) reads half the logarithm of one
third of the marked spatial trace of the metric. Its local classical
justification is [the lapse and evolution theorem](TorusMetric.md).

**Result.** There is a bounded continuation with a self-adjoint Hamiltonian
on the complete zero-total-momentum Hilbert space. Removing the spatial
cutoff gives operator norm convergence of the two-time unitary evolution
and its final-time derivative on every compact clock interval. The classical
Hamiltonian and all its derivatives on a whole inner neighborhood are
unchanged. This is an example with a chosen continuation. The local
constraints by themselves give no prescription for large labels.

Import `TorusClipIdentity` and `TorusClipFlow`. The namespace is
`ADM.Quantum.TorusAtlas.Clip`. All results below through the evolution
equation are proved in Lean. They use the normalized [anti-Wick integral](TorusAntiWick.md).
The underlying physical space is the closed subspace `neutral` spanned by
occupation vectors with vanishing signed sum of the wave momenta.
Particles of zero momentum are unrestricted.

## 1. Where the continuation enters

By `window_exists` choose \(a>0\) with the entire closed radius-\(a\)
sup ball around \((s,0,0)\) in the chart. Here \(a\) is a radius. The
scale factor is \(e^r\). For a polarized wave site \(i\) put
\[
 \omega_i=\exp[-|k_i|_1-|k_i|_2],\qquad b_i=a\omega_i .
\]
For each shear use \(b_i=a\). Convert circular complex labels to real
canonical amplitudes with the [same normalization](SCALE-CLOCK.md),
\(d=\sqrt{\hbar}>0\), shear width \(\rho>0\) and arbitrary site widths
\(w_i>0\). For example the two standing positions and momenta at a site are
\[
 X_i=(d/w_i)(\Re(z_++z_-),\Im(z_+-z_-)),\qquad
 P_i=d w_i(\Im(z_++z_-),-\Re(z_+-z_-)).
\]
For shear they are \(\sqrt{2}d\,\Re z/\rho,\sqrt{2}d\rho\,\Im z\).
Apply the following map to each position and momentum block **separately**.
For \(v\in\mathbb R\) or \(\mathbb R^2\) put
\[
 u=\|v\|^2/b_i^2,\qquad
 C_i(v)=v\,[1+(4u-1)\theta(4u-1)]^{-1/2},
\]
where \(\theta\) is Mathlib's smooth transition from zero to one on
\([0,1]\). For \(u\le1/4\) this fixes \(v\). For \(u\ge1/2\) the output
has length \(b_i/2\). Throughout the transition it has length at most
\(b_i\) and at least \(b_i/2\). Rotations of the standing pair commute
with this operation. It does not globally preserve the symplectic form.
It defines a real function to quantize by precomposing the energy with
\(C\). Quantizing by discarding every sample outside the common chart
would instead [force the operator to zero](TorusPhase.md).

`data` divides the capped wave amplitudes by \(\omega_i\) for the atlas.
`symbol` evaluates the full reduced \(H\) there. `encode` gives explicit
inverse labels before saturation for **every** bounded normalized pair
\((x,p)\). No square summability of these labels is needed or claimed.
`exact_energy` and `jets` imply
\[
 D^n [\,\mathrm{symbol}(d,r,\mathrm{encode}(x,p))\,]
    =D^n H(r,x,p)\quad(n\ge0)
\]
for \(|r-s|<a,\ \|x\|_\infty,\|p\|_\infty<a/4\), with derivatives in
all the classical coordinates together. This identity concerns the symbol.
A coherent-state matrix element includes a Gaussian integral.


## 2. Why the infinite spatial limit exists

For any finite set of polarized sites \(S\), retain both circular labels
at each site and all the shears. `section_formula` shows that `part` is
exactly the finite reduced energy evaluated on the restricted, saturated
data. In particular the constrained correction to momentum is solved
again. The cutoffs are directed by inclusion. There is no restriction on
the spectator labels and no particle cutoff.

The atlas factors \(H=H_{\rm w}\circ W\). The linear map \(W\)
(`weaken`) divides both wave sequences by a fourth power of wave
frequency and leaves the scale and shear unchanged. The operator norm
limit of its finite-rank truncations is compact. Thus \(W\) sends the
common closed ball into a set with compact closure inside the analytic
domain. Uniform continuity of \(H_{\rm w}\) there gives `section_limit`,
\[
 \sup_{|r-s|\le a,\,z}
 \left|H(r,C_S(z))-H(r,C(z))\right|\longrightarrow0 .
\]
The same argument gives continuity of the symbol in the product topology
on the labels, even though the strong sup norm of the raw coordinates
need not be finite. `section_invariant` proves translation invariance
using the projected constraint solve. `invariant` passes it to the limit.

Write \(A(r)=T(H(r,C))\) and \(A_S(r)=T(H(r,C_S))\) on `neutral`,
where \(T\) denotes the normalized anti-Wick integral. Positivity of
the quantization means \(T(f)\ge0\) for \(f\ge0\). The Hamiltonian
itself need not be positive. Both operators are bounded self-adjoint
and norm-continuous in \(r\). The difference estimate for \(T\) gives
`op_limit`, uniformly in the positive widths and \(d\),
\[
 \sup_{|r-s|\le a}\|A_S(r)-A(r)\|\longrightarrow0 .
\]
Each comparison uses the same parameters in both terms. This statement
does not assert that arbitrary choices of widths at successive cutoffs
converge to one operator.

## 3. The resulting clock evolution

Use `continuum` for \(A\), `cylinder` for \(A_S\). For \(r\) outside
the window `time` holds the energy fixed at the nearer endpoint.
This only avoids partial functions in the [propagator construction](TorusUnitary.md).
Inside the window `schrodinger` gives
\[
 i\hbar\partial_t U(r,t)=(-4/c)\,A(t)U(r,t),\qquad U(r,r)=1.
\]
`TorusUnitary.Path.cocycle` gives exact composition and `evolve_symm`
the inverse. For every fixed \(d>0\), `uniform_graph` gives
\[
 \sup_{r,t\in I}\left(\|U_S(r,t)-U(r,t)\|+
 \|\partial_tU_S(r,t)-\partial_tU(r,t)\|\right)\longrightarrow0
\]
on each compact interval \(I\). Indeed the propagator difference alone is
at most \(|4/c|\,|t-r|\sup_I\|A_S-A\|/\hbar\). The estimate deteriorates
as \(\hbar\) decreases. A classical limit after removing the cutoff
requires separate control.

This quantizes the gauge-reduced vacuum Hamiltonian with a particular
regularization of large amplitudes. It neither constructs an unsmeared
Wheeler–DeWitt operator on all metrics nor establishes equivalence
under arbitrary changes of foliation. A nonzero observable slope requires
a separate calculation as well.
