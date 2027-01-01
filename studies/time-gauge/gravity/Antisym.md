# Exact metric information in antisymmetric scalar accelerations

These are operator identities in \(\mathrm{End}_{\mathbb C}(\mathrm{Wave})\) on the
smooth, positive, three-dimensional ADM configuration domain of this project.
The lapse is the half-density lapse and the kinetic operator uses the existing
contact subtraction. The parameter \(t\) is the joint field dilation parameter,
with \(q\mapsto e^{4t/3}q\) and \(\phi\mapsto e^{-t}\phi\).
All statements apply to arbitrary allowed scalar interactions and cosmological
terms, including zero.

## What is read

Write \(I[h]\) for normalized torus integration and \(M_h\) for multiplication
by \(I[h]\). Use \(v=\sqrt{\det q}\), \(\sigma=\sqrt v\), \(\nu=1/\sigma\), and
\(C_f=M_{f\sigma\phi}\). The controls \(r,s,f,n,a\) are ordinary smooth torus
functions fixed independently of the configuration. Set
\[
H_t(r)=e^t\operatorname{conj}_t(H_{1/2}(r)),\qquad
\delta_r A=i[H_t(r),A],\qquad
X(r,s;f;n,a)=[(\delta_s\delta_r-\delta_r\delta_s)C_f,\delta_n C_a].
\]
Define \(X_1=X(r,s;f;n,a)\), \(X_2=X(r,s;1;n,af)\),
\(X_3=X(rf,s;1;n,a)\) and \(X_4=X(r,sf;1;n,a)\).
The central finite-scale identity is
\[
\boxed{\displaystyle
e^{4t/3}\frac{i}{5}(3X_1-7X_2+2X_3+2X_4)
= M_{na\,\nu^3 q^{ij}(\partial_i f)(r\partial_j s-s\partial_j r)}.}
\]
It holds for every real \(t\), including the original \(H_{1/2}\) at \(t=0\).
Only normals and linear scalar probes occur on the left. In particular the
calibration requires no metric multiplication as an input, no special scalar
profile, no phase ansatz and no small-field approximation.

## Why the cancellation works

Put \(\xi=v^{-1}q^{-1}(r\,ds-s\,dr)\) and
\(L_\xi f=\xi(f)+\frac12(\operatorname{div}\xi)f\). The bracket order above
gives \((\delta_s\delta_r-\delta_r\delta_s)C_f=[[H_t(r),H_t(s)],C_f]\).
This equals \(-e^{-4t/3}M_{\sigma\phi L_\xi f}\). The sign in \(X\) is
therefore \(-i\) in the following expansion. Interchanging the acceleration
order or the final commutator changes the sign.

With \(b=na\) and \(\chi_b=-b\phi/(8v)\), the exact formula is
\[
X=-i e^{-4t/3} M_{P+e^{-2t}R},\qquad
P=b\nu L_\xi f,\qquad
R=\sigma\phi\left[-\frac72\chi_b L_\xi f-\frac52 f\,\xi(\chi_b)\right].
\]
The metric part of the mixed scalar variation has \(V_b q=2\chi_b q\).
Thus \(V_b\xi=-5\chi_b\xi\) and the divergence differentiates \(\chi_b\).
Dropping that derivative would spoil the cancellation. The three scaling
weights of the outer normals supply \(e^{3t}\). The densities \(P,R\)
scale by \(e^{-13t/3}\) and \(e^{-19t/3}\), respectively.

The difference of \(P_1\) and \(P_2\) removes the divergence. A second identity,
\(\xi(rf,s)+\xi(r,sf)=2f\xi(r,s)\), gives
\(L_{\xi(rf,s)}1+L_{\xi(r,sf)}1=2f L_\xi 1+\xi(f)\).
The coefficients \(3,-7,2,2\) send the four \(P\)'s to \(5b\nu\xi(f)\)
and annihilate the four \(R\)'s exactly. This proves the displayed identity.

## Recovery and sharpness

Set \(r=n=1\). Pairing against arbitrary smooth \(a\) determines
\(\nu^3 q^{ij}\partial_i f\,\partial_j s\) by separation of smooth functions.
For each spatial point and coordinate index one can prescribe the corresponding
unit gradient there with smooth periodic functions. Thus the readings determine
\(B=\nu^3 q^{-1}\). In dimension three,
\(\det B=\nu^9/v^2=\nu^{13}\). Positivity fixes \(\nu\), hence \(q\).
Equality of the normalized data is equivalent to equality of the metrics,
even when the scalar profiles, dilation parameters, interactions and
cosmological terms differ. Adding the original \(C_f\) readings determines
\(\sigma\phi\) and therefore the full configuration.

For every configuration there is a fixed choice of controls yielding a
nonzero calibrated coefficient at every scale. Even a single uncalibrated
commutator has a nonzero leading coefficient for suitable controls.
The limiting topology is evaluation on each fixed wave and configuration.
There is no norm-uniform estimate on the full domain.

## Shift and phase invariance

The separate shift proof uses the derivative \(J_t\) of the configuration
dilation. A shift variation with
\(S(P_t z)=d J_t S(z)\) gives
\(\operatorname{conj}_t(D_S)=dD_S\) on all polynomial waves. This follows
from pullback of the momentum pairing on atoms and the product rule.
For prescribed \(X\), \(d=1\). For the half-lapse structure shift,
\(d=e^{-10t/3}\), including its spatial derivatives. Consequently
\[
 [H_t(r),H_t(s)]=i e^{-4t/3}D_\xi,\qquad
 [D_X,H_t(r)]=i H_t(L_X r).
\]

A common local shift of phase acts algebraically by
\(A\mapsto A+k[A,M_h]+(k^2/2)[[A,M_h],M_h]\).
The raw \(X\) and calibrated response remain unchanged for any \(k\in\mathbb C\)
and any allowed label \(h\), including the successive volume and curvature
tilts in the expanding branch. The proof needs the tested double bracket
to commute with the phase. The phase itself can transform under shifts.
This uses the finite commutator expression on the polynomial domain without
assuming exponential operators there, or a differentiable time-dependent
unitary implementation.

## Lean entry points

All results are in `ADM.Quantum.Response.Antisym`.

| Root import | Main declarations |
| --- | --- |
| `AntisymSharp` | `delta_scaled`, `cross_eq`, `cross_limit`, `sharp_cross`, `calibrated_eq`, `calibrated_base`, `normalized_at`, `sample_iff`, `full_separation`, `sharp` |
| `AntisymPhase` | `tilt_double`, `Admissible.dressed`, `Admissible.cross`, `phase_cross`, `phase_readout` |
| `AntisymShift` | `shift_pullback`, `shift_conj`, `spatial_conj`, `scaled_HH`, `scaled_DH` |

## Physical scope

The readout is an identity before imposing the constraints. Evaluating on the
constant seed returns its multiplication coefficient. This evaluation assumes
access to the kinematic configuration and does not provide a Born measurement.
Recovering an arbitrary spatial metric uses a full family of smearings.
An individual smearing is coordinate dependent. The computation supplies no
physical inner product, no proof of descent to a quotient, and no clock
parameter selected by the constraints. It identifies which metric information
is present in the unprojected scalar response and how quickly it decays
under the prescribed rescaling.
