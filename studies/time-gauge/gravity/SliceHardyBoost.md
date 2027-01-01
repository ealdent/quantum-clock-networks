# Positive-frequency translations and common phase boosts

The modules use `ADM.Slice.Hardy` and the existing unitary Fourier
transform `Gowdy.Weyl.fourier` on `Shift.H`, namely \(L^2(\mathbb R,dr)\).
`SliceHardyBase` defines `positive` as the kernel of Fourier transformation
followed by the negative half-line multiplier. `mem_iff` gives its
almost-everywhere support criterion. This kernel is closed, hence
`Space` is complete and the inclusion `embed` is isometric.

`SliceHardyGroup` restricts translation to this subspace. `group` proves
joint continuity of the action, the group law and preservation of inner
products. With \((U_t x)(r)=x(r-t)\), `fourier_flow` gives the phase
\(e^{-it\xi}\) in Fourier coordinates. No generator-domain condition on the
input is required for these identities.

## A common boost for many readings

Write \(W_n=W(0,n)\), so \(W_n x(r)=e^{inr}x(r)\). In
`SliceHardyBoostBase`, `lift n x` discards the part of \(\widehat x\) below
\(-n\), applies the inverse Fourier transform, and multiplies by the phase.
The result belongs to `Space`. `lift_error_eq` and `discarded_sq` give

\[
\|\mathrm{embed}(\mathrm{lift}(n,x))-W_n x\|^2
=\int_{\xi<-n}|\widehat x(\xi)|^2\,d\xi.
\]

Continuity of the integral on decreasing sets proves `lift_error` for
every fixed \(x\). `SliceHardyBoostPacket` normalizes the retained state
and uses a fixed unit packet with Fourier support \([0,1]\) if the retained
norm vanishes. For unit input the distance from \(W_n x\), denoted \(e_n(x)\),
is bounded by twice the discarded norm, including this fallback case.
`packet_unit`, `packet_error` and `exists_packets` formalize the result.

`SliceHardyBoost` assumes a bounded linear operator \(A\) acts by a single
scalar symbol almost everywhere for each input. Such an operator commutes
with \(W_n\). For unit \(x,y\), put \(v_n(x)=\mathrm{embed}(\mathrm{packet}(n,x))\).
The exact invariance `boost_matrix` and Cauchy–Schwarz give

\[
|\langle v_n(x),A v_n(y)\rangle-\langle x,A y\rangle|
\le \|A\|\,(e_n(x)+e_n(y)).
\]

`packet_matrix_uniform` makes the convergence simultaneous for all
multiplication operators of norm at most one. `packet_expectation_bound`
specializes to one state with coefficient \(2\|A\|\). Neither the cutoff
nor the normalization uses the tested observable. The same \(n\) works
for any fixed finite list of input pairs by taking a maximum threshold.

These are approximation statements for scalar multiplication readings.
They do not claim norm convergence of the packets to the original
unboosted states, uniformity over all unit input states, a uniform energy
budget, or preservation of the positive-frequency subspace by arbitrary
multiplication operators.

## Post-boost compression and products

`SliceHardyBoostProject` proves the exact orthogonal projection identity
\(\mathrm{lift}(n,x)=J^* W_n x\), where \(J=\mathrm{embed}\). The shifted
discarded term has Fourier support in the negative half-line. It is
therefore orthogonal to every \(Jv\). In particular this lift is linear
and its norm tends to \(\|x\|\) for every fixed \(x\).

In `SliceHardyBoostApprox`, `Approx B A` means
\[
 \|B\,\mathrm{lift}(n,x)-\mathrm{lift}(n,Ax)\|\longrightarrow0
 \qquad\text{for every fixed }x.
\]
For a scalar multiplier \(A\), `lift_intertwines` and `approx_compress`
prove this with \(B=J^*AJ\). Indeed the difference is
\(J^*A(J\,\mathrm{lift}(n,x)-W_nx)\), which tends to zero by boundedness.
The property is preserved by complex linear combinations, finite sums,
products in the given order and powers. The identity and zero are
included. This licenses repeated applications to a common lifted input,
without assuming exact multiplicativity of compression.

`Approx.norm_le` proves \(\|A\|\le\|B\|\), so `Approx.unique` identifies
at most one full-space operator for each \(B\). Contractivity in the other
direction gives `norm_compress` for scalar multipliers. The convergence
in the definition of `Approx` is strong on each lifted input and carries
no uniform rate over the input unit sphere.
