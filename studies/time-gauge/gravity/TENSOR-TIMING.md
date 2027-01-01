# Recovering an entire time profile from the tensor response

**Given exact complex amplitudes, the first-order experiment distinguishes any two smooth coupling histories that differ in the observation interval.** There is no upper bound on the length of the interval. High-frequency data suffice mathematically. The claim concerns uniqueness, with no guarantee of noise stability.

Use [the smooth experiment](SWITCHED.md) and import `TensorCubicIdentifies`. In `ADM.Quantum.HJ.TensorCubic.Window.Scan`, `pulse_iff` states, for \(s<t,\ H=-c/4\ne0\), smooth complex switches \(f,p\) vanishing near the endpoints, and any free output reading \(u\),
\[
 \Xi(f;u)=\Xi(p;u) \iff f|_{[s,t]}=p|_{[s,t]} .
\]
At this stage the background is fixed. The amplitudes refer to the same apparatus and the same free vacuum. A common phase is handled by interference with that vacuum. These are first derivatives at zero coupling. No experimental access to arbitrarily short wavelengths or unlimited statistics is assumed to be practical.

## Which modes are needed?

For each positive integer \(j\) use the [rotated triples](EinsteinRotated.md) with lengths \(3x,4x,5x\), \(x=\sqrt{n^2+j^2}\). There is a nonzero polarization in the actual basis for every \(n\ge1\). One such polarization at every sufficiently large \(n\) for each \(j\) suffices. The starting index may depend on \(j\). `identifies` proves this stronger statement directly. A single uniformly spaced sequence of scales would leave a possible alias for a long time window. The rotated triangles remove that restriction.

## Removing the tensor polynomial

Let \(w=a f,\ z=-i\eta,\ D_c v=i(a v)'\) and put
\[
 G_f=w+D_c(w z)+\tfrac{47}{144}D_c^2(w z^2)
                      +\tfrac{60}{1728}D_c^3(w z^3).
\]
For these triangles \(S=12x,\ P_2=47x^2,\ P_3=60x^3\). Integration by parts (`D_freq`, `spectrum`, `observed`) gives
\[
 B_g(f)/(i V_g M_g)=F_f(x)=\int_s^t G_f(r)\exp(i12x\eta(r))\,dr .
\]
`nonzero` justifies the division. All transforms and derivatives use real frequency. `transform_deriv` and `iterates` justify the integral formula with the extra factor \((12i\eta)^m\). On a finite interval this gives \(|F_f^{(m)}|\le A R^m\).

`WindowSampling.unique_tails` uses repeated Rolle interpolation for each real component. In a band \(N\le n<2N\) take \(1\le j\le M\) with \(M\) fixed and \(N\ge M^2\). The \(MN\) nodes are distinct and lie within \(3N\) of the origin. For a difference vanishing on those nodes the factorial in the interpolation bound beats the derivative and distance factors when \(M\) is large enough. This gives \(F_f=F_p\) on the entire real line.


Write \(J_m(v)=\int_s^t v(r)\eta(r)^m\,dr\). Integration by parts in the other direction gives \(J_{m+1}(D_c v)=-i(m+1)J_m(v)\). Consequently, for \(m\ge3\),
\[
 J_m(G_f)=\frac{(1-m)(5m^2-57m+144)}{144}\,J_m(a f).
\]
`effective_J` proves the identity and `factor_ne` proves the factor is nonzero for every \(m\ge8\). Applying this to \(f-p\) and taking the derivatives of \(F_f-F_p\) at zero gives equality of all moments of \(a f,a p\) from degree eight onwards. The time \(\eta\) is strictly increasing and never zero on the interval. `WindowMoments.unique` uses polynomial approximation on a compact interval to conclude equality of the continuous profiles. Finally \(a>0\).

## From probabilities to complex amplitudes

Import `TensorCubicTrials`. The statements below are in `Window.Readout`. Let \(p\) now denote the free output vacuum and \(q\) one balanced three-quantum excitation at the output. They are orthogonal unit vectors. For \(z=1,-1,i,-i\), take the binary event projecting on the line through \(p+zq\). If \(P_z\) is its probability on a unit vector \(Y\), `coherence_eq` proves
\[
 \tfrac12(P_1-P_{-1})+\tfrac i2(P_i-P_{-i})
 =\overline{\langle p,Y\rangle}\langle q,Y\rangle .
\]
These events act on the space fixed by translations. The zero extensions commute with all translations by `Torus.extend_invariant`. Their common output basis is determined by the free probe rate \(R=Ha\) alone. `at_rate` proves that using \(c'=-4R,\ t'=0\) gives exactly the same basis. Thus the analyzing apparatus can be set from free probabilities, independently of the unknown proper time.

`Trials` allows a unit preparation family \(Y(\alpha)\) with \(Y(0)=p\), vacuum overlap tending to one and \(\langle q,Y(\alpha)\rangle/\alpha\to B_g(f)\) for every tested \(q\). The derivative of the displayed probability combination is then \(B_g(f)\) by `Trials.slope`. `model_trials` constructs the normalized ray through \(p+\alpha\Xi(f;t)\) for every real \(\alpha\). It realizes the first variation and provides a consistency check. It supplies no higher-order interacting dynamics. The measured coherence is invariant under a common phase of the state. Comparing only \(|B_g|^2\) would already lose the sign of \(f\).

For an unknown background, [calibration](CALIBRATION.md) gives the exact remaining ambiguity and a one-triangle protocol that resolves it.
