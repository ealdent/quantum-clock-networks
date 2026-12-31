# What the first position tests leave open

For the [two-lapse test](LapsePair.md), three statements can be separated.

1. **Exact velocity matching can be weakened.** On a complex Hilbert space with arbitrary multiplicity, the part of the normal velocities that can violate matching must by itself produce a large negative contribution to the signed bracket. Any order-zero bound on that part rules out a nonvanishing structure shift. No cyclic vector or choice of complex conjugation enters the proof.
2. **Disjoint support at the initial state does not suffice.** A real symmetric construction below passes the weak kinetic and spatial tests for every smooth lapse, including the prescribed nonzero spatial coefficient. Its velocities vanish for disjoint input supports. Local derivatives acting separately on the lapse and position label invalidate matching.
3. **One more disjoint test excludes the entire example law.** This uses just one normal acting on one centered first reading. The product to which the other order would apply the normal is identically zero. There is a positive lower bound on the error for *every* realization of the law satisfying the contact and first-row symmetry.

The [Lean entry point](LapseMatchNext.lean) is in `ADM.LapseShell.Dual.Split`. The projection argument and the obstruction from an additional commutation test are formal. For the example the spectral inverse, differential algebra and implication from individual channel pairings to the tested laws are formal. The random law, its realization of those pairings, and the dense symmetric extension are analytic arguments below.

## Removing only the unmatched directions

Use the real inner product `realPair`, denoted by \((\, ,\, )\). Retain the notation \(F_p=A_p=M(pa)\), \(a=(1+v)^{-1}\), \(\gamma=v a^4\), \(M\) the normalized spatial mean. Write \(U_l(p)=H_lF_p\psi\) and \(V_l(p)=U_l(p)-F_p H_l\psi\). Let \(\mathcal E(f)\) be the state-weighted expectation of \(M(f\gamma)\).

For each of the two lapses require only symmetry on pairs of first readings, \((U_l(p),F_q\psi)=(U_l(q),F_p\psi)\), and the diagonal contact of [LapsePair](LapsePairSignal.lean). Since the multipliers commute, the same symmetry holds for \(V_l\). [Polarization](LapseMatchNextPolar.lean) gives
\[
   (V_l(p),F_q\psi)=-\tfrac38\kappa\,\mathcal E(lpq).
\]
Consequently every first reading lies in the real orthogonal complement of
\[
   W=\overline{\operatorname{span}_{\mathbb R}}
     \{V_m(p)-V_l(q)\mid mp=lq\}.
\]
Project onto \(W\) by \(Q\) and onto its complement by \(P\). The projected velocities \(PV\) match exactly. Neither projection needs to preserve the domain, commute with positions, or be complex linear. One may instead use any orthogonal splitting that fixes the first readings in the retained part and kills the differences there.

On a signed patch of varying \(m/l\), use the angular probes \(C_n,S_n\) of [LapsePhaseProbes](LapsePhaseProbes.lean). For either projection \(T\), form the bracket with both hits projected,
\[
 B_T(p,q)=(TU_l(p),TU_m(q))-(TU_m(p),TU_l(q)),\quad
 \Phi_T(N)=\sum_{n<N}\frac{B_T(S_n+S_{n+1},C_n+C_{n+1})}{n+1}.
\]
The total signed sum is exactly \(\Phi_P+\Phi_Q\). Only inner products of vectors in the same part occur. These are projections of *hits*, including their backward terms. The [finite estimate](LapseMatchNextEnergy.lean) for \(\Phi_P\) has the original unprojected constants. With \(h_N=\sum_{n<N}1/(n+1)\), contact strength \(b>0\), and fixed \(D\), the [tail estimate](LapseMatchNextTail.lean) gives the stronger statement
\[
   3 b^2(h_N-h_K)^2
   \le (D+8\Phi_P(N))\sum_{K\le n<N}
       \big(\|F_{C_n}\psi\|^2+\|F_{S_n}\psi\|^2\big).
\]
Indeed apply Cauchy–Schwarz to the signal on the tail alone, bounding its nonnegative cost by that of the whole band. The mass in the sum can be made arbitrarily small uniformly in \(N\ge K\). Thus \(\Phi_P(N)/(1+h_N)^2\to+\infty\). This strengthening uses a fixed state as the cutoff increases.

* `retained_square` proves this growth. Under an upper bound \(O(1+h_N)\) on the total signed sum, [`necessary`](LapseMatchNextMetric.lean) forces \(\Phi_Q(N)/(1+h_N)^2\to-\infty\). Even an eventual lower bound \(-C(1+h_N)^2\) on \(\Phi_Q\) suffices for `square_rise` to give `Dual.Rises` for the total.
* A sufficient check is that \(\|QV_l(p)\|\) and \(\|QV_m(p)\|\) remain bounded on each set \(\|p\|_\infty\le B\). This includes finite Hilbert-vector measures in space, even atoms. A component orthogonal to \(W\) is unrestricted. One can check this on finite Gram matrices by requiring \(|(V_l(p),w)|\le C_B\|w\|\), and likewise for \(m\), for every finite real combination \(w\) of discrepancies. Density and the projection identity give exactly the norm criterion. The backward products already satisfy the uniform bound. [`finite_rise`](LapseMatchNextRise.lean) uses the resulting uniform bound on the discarded bracket. [`metric`](LapseMatchNextMetric.lean) concludes \(l\,dm-m\,dl=0\) under the original spatial law and current moment.
* Bounding *only* a difference of two large currents is a different condition. The bound here tests each velocity along the closed span of such differences. This matters when the same direction carries both current and discrepancy.

## A real construction with local first velocities

Fix \(\kappa\ne0\), any real \(\beta\), \(t=\beta/2\), \(0<\epsilon<1/2\). On the three-torus draw \(k\in\mathbb Z^3\) with probability \(Z^{-1}(1+|k|^2)^{-4}\) and an independent uniform phase \(\theta\). At sample \(z=(k,\theta)\) use
\[
 a_z(y)=\tfrac12+\epsilon\sin(k\cdot y+\theta),\qquad
 v_z=(1-a_z)/a_z,\qquad g_z=v_z^{2/3}\mathbf 1 .
\]
Use a fixed zero matter field if needed. These are smooth, strictly positive metrics of volume \(v_z\). The metric and inverse are uniformly bounded. The first spatial derivatives are \(O(1+|k|)\), square integrable over the samples. The series defining \(Z\) and that second moment converge by counting \(O(j^2)\) points in a unit radial shell of radius \(j\).

### The scalar output

Let \(S=1-\Delta\), \(X_p=A_p-\tfrac12 M(p)\), \(\delta=\epsilon^2/(2Z)\), and \(\bar\gamma=\mathbb E[(1-a_z(y))a_z(y)^3]>0\), independent of \(y\) by the phase average. Then
\[
 \mathbb E X_p=0,\qquad
 \mathbb E X_p X_q=\delta\,\mathcal C(p,q),\qquad
 \mathcal C(p,q)=M(pS^{-4}q).
\]
Indeed the phase average of two sines is half the cosine of the difference. Summing over \(k\) gives the indicated Fourier multiplier, including the constant mode. In [`covariance`](LapseMatchNextScore.lean), for each unoriented nonzero ray and each sine or cosine, the trace over matrix entries of either polarization gives squared norm 2. Both polarizations and the factor \(1/2\) therefore give weight 2 for the pair of opposite wavevectors. The constant term is \(M(p)M(q)\). The file proves \(\mathcal C(S^4 f,g)=M(fg)\) through the project's scalar Parseval identity.

Put \(c=-3\kappa\bar\gamma/8\), \(B=c^2/\delta\), \(Y(f)=(c/\delta)X_{S^4f}\). This output has
\[
   \mathbb E[Y(f) A_q]=cM(fq),\qquad
   \mathbb E[Y(f)Y(g)]=B\,M((S^2 f)(S^2 g)).
\]
All displayed pairings use real labels, with complex linear extension on the input domain.

### Two extra outputs

Expand \(S^2(np)=\sum_i x_i(n,p)\) by the product rule, with each \(x_i(n,p)=(D_i n)(E_i p)\) a product of signed partial derivatives, including order zero. Take the ordinary finite list from [`jets`](LapseMatchNextJets.lean). In a spatial \(L^2\) channel for every ordered pair of entries set
\[
   W_n(p)_{ij}=\sqrt{B/2}\,[x_i(n,p)-x_j(n,p)].
\]
The identity
\[
    \Big(\sum_i x_i\Big)\Big(\sum_i y_i\Big)
      +\tfrac12\sum_{ij}(x_i-x_j)(y_i-y_j)=d\sum_i x_i y_i
\]
for a list of length \(d\) makes the combined Gram pairing of \(Y(np)\) and \(W_n(p)\) with the corresponding outputs at \(m,q\) symmetric under exchange of \(n,m\). This is an exact cancellation of the skew form, with positive Hilbert norms throughout.

One further spatial \(L^2\) channel supplies the actual spatial law. Define at each sample
\[
 R_n=-a^2\operatorname{div}(v g^{-1}\nabla n),\qquad
 G_n(p)= A_p n + t p R_n .
\]
The inverse metric is symmetric, so the cross-gradient terms cancel in
\[
 lR_m-mR_l=-a^2\operatorname{div}\big(vg^{-1}(l\nabla m-m\nabla l)\big).
\]
This is precisely the cap current, with \(D_{lm}(p)=M(p(lR_m-mR_l))\). Direct multiplication gives
\[
 M(G_l(p)G_m(q)-G_m(p)G_l(q))=t(A_pD_{lm}(q)-D_{lm}(p)A_q).
\]
[`carrier_spatial`](LapseMatchNextCarrier.lean) uses the actual ADM definition. For fixed smooth labels the norm of \(R_n\) is \(O(1+|k|)\), so all pairings and the required first current moment are integrable.

### Symmetric operators and domain

Use \(L^2\) of the sample law with complex fiber given by the orthogonal sum of a scalar, the ordered-pair channels, and the last spatial channel. All positions act by real scalar multiplication. Take \(\psi=(1,0,0)\), with norm one. On the complex span of the state and first readings prescribe
\[
 H_n\psi=(0,0,n),\qquad
 H_n F_p\psi=(Y(np),W_n(p),G_n(p)).
\]
These assignments are well defined since \(\|X_p\|^2=\delta\|S^{-2}p\|_2^2\) and \(X_p\) has zero mean. The only nonzero pairings within this domain are \(cM(npq)\) on two real first readings. They are symmetric. The velocity is \((Y(np),W_n(p),t p R_n)\), zero for disjoint supports of \(n,p\). By the channel identities the diagonal kinetic contact and exact weak spatial law hold at every smooth lapse pair. [`Channels.contact` and `Channels.spatial`](LapseMatchNextChannels.lean) derive these conclusions from the individual pairings.

For clarity the symmetric operators can be made densely defined on one common domain. Let \(K\) be the closed scalar span of \(1,X_p\). Adjoin the entire scalar \(K^\perp\) with zero action. In the other channels adjoin finite sums of functions supported on finitely many \(k\), bounded measurable in phase and smooth in the channel coordinate, using simple tensors in phase and space. This is dense in those channels. For each such vector \(y\), define \(H_n y\in K\) by the adjoint pairing against the first domain. The functional is bounded there. In fact its value on \(b\psi+X_p\psi\) is bounded by \(C_{n,y}(|b|+\|S^{-2}p\|_2)\). The \(W\) derivatives transfer by integration by parts to smooth tests. The remaining coefficients multiplying \(p\) are smooth after averaging over a finite set of frequencies and phase, with all fixed derivative bounds uniform there. For a smooth coefficient \(h\), \(|M(ph)|\le\|S^{-2}p\|_2\|S^2 h\|_2\). Riesz representation gives the required symmetric extension, with zero auxiliary-to-auxiliary block and real linearity in the lapse. No self-adjointness or invariance under another normal is used.

This domain can even be kept invariant under every \(F_p\). For an arbitrary scalar \(u\in L^2\) its conditional \(L^2_\theta\) norm at \(k\) grows at most as \(C_u(1+|k|^2)^2\), by the weight of that atom. The centered multiplier \(X_p(k,\theta)\) decays uniformly in phase faster than every inverse power of \(|k|\). Consequently \(X_p u\) projects into \(K\) as a constant plus \(X_h\) for a smooth \(h\). Indeed at each nonzero oriented frequency the projection extracts the first sine and cosine coefficients in phase, combining opposite frequencies with their equal weights. These coefficients decay rapidly, so their spatial Fourier series and all derivatives converge absolutely. At zero frequency just the sine coefficient is needed. Thus multiplication by the constant plus \(X_p\) preserves the scalar domain. The finite-frequency auxiliary domain is also preserved. The full polynomial contact identities cannot hold by [LapseOne](LapseOne.md). The disjoint test below identifies a distinct failure on a first reading.

### A scalar realization with purely imaginary differences

There is also an analytic variant on scalar \(L^2\) of metrics, allowing complex normal outputs. It makes clear why even all real mixed tests need not enforce matching. The only spatial identity used here is the state-averaged identity in [LapsePair](LapsePair.md).

Replace the extra channels by independent random marks \(j,x,\sigma\), uniform respectively on the \(J\) channels (including the last), the torus and \(\{\pm1\}\). Embed an auxiliary list \(w\) in scalar \(L^2\) by \(i\sigma\sqrt J\,w_j(x)\). This is an isometry orthogonal to all functions of the original sample. It commutes with the cap positions. Use zero action on the surplus orthogonal complement when transporting the dense symmetric operators.

To make the metric itself carry these marks, choose a uniformly bounded positive determinant-one matrix \(B_{j,x,\sigma}\) with bounded inverse that determines all three marks. For example take \(B=L^\top L\), with \(L\) upper triangular, positive diagonal \((s,1,1/s)\) using distinct \(s\in[1,2]\) for \((j,\sigma)\), and its three strictly upper entries the coordinates of \(x/(2\pi)\) in a half-open cell. Use metric \(v_z^{2/3}B\). It has the same cap and volume. Its normalized shape recovers \(B\), then the Cholesky factor recovers the marks. For uniqueness of the original sample combine opposite frequencies into a single oriented ray with uniform phase. At frequency zero record just the sine of the phase, with its induced law. The observed volume recovers precisely these data, by its cap Fourier coefficients. Thus one can work with scalar functions of the metric alone.

In the last channel compute \(R_n\) using \(v_z^{-2/3}\mathbb E B^{-1}\) in place of the inverse metric. For fixed original sample the true cap current is linear in the spatially constant matrix \(B^{-1}\), and the first readings are mark-independent. Hence averaging the true spatial side over marks gives exactly the expression with this effective coefficient. It is this expression that the isometry realizes. The same dense extension argument applies. The new velocities still vanish for disjoint supports, and for \(mp=lq\) the scalar score cancels, leaving a purely imaginary difference. [`imaginary`](LapseMatchNext.lean) proves equality of the two weak mixed values against every real domain test in this case. It gives no prescribed ADM value for an arbitrary other position's mixed symbol. This scalar construction only claims the averaged spatial law. The original fiber construction realizes the spatial pairing of its last channel sample by sample.

## A disjoint test that every such law fails

This obstruction depends only on the one-wave form of the readings. It allows any law of frequency, phase and amplitude for which the other stated assumptions hold. Write \(\tau_i\) for translation by \(\pi\) on axis \(i\). Let
\[
 l=\chi(2\cos x_0-1)\chi(2\cos x_1-1),\qquad
 r=l-\tau_0l,\qquad p=\tau_1 r,
\]
with \(\chi\) the smooth transition from 0 to 1 on \([0,1]\). On the support of \(l\), \(\cos x_1\ge1/2\). On the support of \(p\), \(\cos x_1\le-1/2\). Also \(lr=l^2\). For any sample of the form \(a_z=a_0+\epsilon_z\sin(k_z\cdot x+\theta_z)\),
\[
       A_p(A_1-a_0)=0,\qquad |A_r|=|A_p|.
\]
For nonzero \(k_z\), \(A_1=a_0\). For zero frequency both mean-zero tests vanish. A half-period translation changes a Fourier coefficient only by a sign. [`Single.readings` and `Single.obstruction`](LapseMatchNextWitness.lean) check these identities and their application.

Take \(y=(F_1-a_0 I)\psi\), already in the domain. Then \(F_p y=0\) and \(F_pH_l y=F_p V_l(1)\). Polarization, the equal magnitudes above and Cauchy–Schwarz force
\[
  0< \tfrac{3|\kappa|}{8}\mathcal E(l^2)
   \ \le\ \|F_pH_l y\|\,\|\psi\| .
\]
In particular \(H_lF_p y=0\ne F_pH_l y\) for spatially separated \(l,p\). This holds on every nonzero state satisfying the given symmetry and contact on the stated smooth positive ensemble. The more general [`disjoint_cost`](LapseMatchNextProduct.lean) uses any probes with \(A_p(A_q-a_0)=0\), \(|A_r|\le C|A_p|\), and contact \(\mathcal E(lqr)\).

Thus the construction passes disjoint commutation on \(\psi\) but fails it on an explicitly specified centered first reading. The failure does not require forming a product of normals, or even enlarging the original domain. A general law need not have this annihilating product. Whether operator locality on first readings constrains the signed discrepancy for broader laws remains open. The example makes no claim of diffeomorphism covariance, of the higher polynomial contact identities in [LapseOne](LapseOne.md), or of a representation of the full constraint algebra.
