# Two gravitational waves force an omitted wave even with homogeneous shear

Import `TorusMix` and open `ADM.Quantum.TorusModuli.Mix`. Consider the exact finite canonical charts including all five homogeneous trace-free modes. Take a nonzero branch parameter \(c\), initial log scale \(r\), flat metric \(e^{2r}I\), zero shape, and comoving momentum \(aK\). The parameter \(a\) is the wave amplitude. Time \(t\) is elapsed log scale. The constraint solution also supplies a non-TT momentum correction.

**Every finite cutoff containing two nonparallel rays and both polarizations of each retained ray admits an escaping pair.** The larger cutoff needs only one more ray, hence two more polarization sites. The small and large canonical solutions start from identical ADM data and energies. All retained velocity pairings agree initially. For sufficiently small nonzero \(a\), the new momentum has a nonzero initial derivative. At every sufficiently small nonzero \(t\), no datum of the smaller chart reproduces the enlarged solution's metric and full momentum even after a common spatial translation. The time neighborhood may depend on amplitude.

## A normalized test

For nonparallel oriented lattice vectors \(p,q\), set \(w=p\times q\). For \(k=p,q,p+q\) take the cosine polarization
\[
 A_k=\frac{|k|^2 ww^T-(w\times k)(w\times k)^T}{|w|^2 |k|^2},
 \qquad U_k(x)=A_k\cos(k\cdot x).
\]
Lean verifies transversality, zero trace and \(\operatorname{avg}(U_k:U_k)=1\). The input \(K=U_p+U_q\) has squared norm two. The sensor \(\theta=U_{p+q}\) has no initial projection when the small chart omits that ray. Fourier selection kills both self terms. The two mixed contractions each carry weight \(1/4\), canceled in sum by the kinetic factor two. Thus
\[
 D=2\operatorname{avg}(\theta:K^2)
   =\frac{|w|^2 (|p|^2+|q|^2+p\cdot q)}
               {|p+q|^2 |p|^2 |q|^2}>0.
\]
This is `incident_trace` with `strength_pos`. For any nested cutoffs containing the two inputs in the smaller and adding the omitted sensor in the larger, `channel_rate` and `channel_reading` give
\[
 \lim_{a\to0}\frac{\dot p_\theta(0)}{a^2}=\frac4c e^{-3r}D,
 \qquad
 \lim_{a\to0}\frac{\dot R_\theta(0)}{a^2}=\frac4c e^{-5r}D .
\]
Here \(p_\theta\) is the canonical momentum component and \(R_\theta\) pairs the shifted physical momentum \(\pi-c\,dV\) with \(\theta\). On the enlarged trajectory \(R_\theta=e^{-2(r+t)}p_\theta\). The limits use a time derivative at the initial point and a separate small-amplitude limit. The sensor itself is phase sensitive. Its identically zero pairing with every translate of the smaller chart gives the orbit separation. The theorem `different_data` restores the volume covector using translation covariance.

## Scope and entry points

* `separates` treats any specified nonparallel pair whose sum is missing. `any_saturated` fixes the first input and selects the second by maximizing its dot product with the first among nonparallel retained rays. Adding the first vector preserves nonparallelity and strictly increases the dot product, forcing a missing ray. `existence` supplies both charts for every \(r\) and \(c\ne0\).
* `radial_step` works for every pair of integer cutoffs \(1\le N<M\). The inputs \((N,0,0)\) and \((0,1,0)\) generate frequency \(\sqrt{N^2+1}\in(N,N+1)\). At right angles \(D=1\), so the leading normalized coefficient in `radial_rate` is independent of cutoff. This gives no uniform bound on the remainder or lifetime and uses input data varying with \(N\).
* `third_rate`, `third_reading`, `leaves_cutoff` and `radial` retain the project's fixed 3–4–5 polarizations. Their signed contraction is \(-1\) because of the polarization conventions. The fixed-family radial witness works for \(N\ge16\), \(M\ge N+5\).

The neutral data satisfy the translation constraints and both reconstructed histories satisfy the exact vacuum constraints on a common local time interval. This proves a failure of invariant truncation for the finite canonical flows. Full spacetime evolution, quotienting by arbitrary diffeomorphisms, convergence for a fixed continuum datum and quantization remain separate questions.
