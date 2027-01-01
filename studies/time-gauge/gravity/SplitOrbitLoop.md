# An operational test for the flat pair of normal pulses

Import `SplitOrbitLoop` and open `ADM.Split.Finite.GNS.Orbit.Loop`. At the flat metric the lapse pair \(f=1,\ g=\cos x_0\) gives \(\beta(f,g)=-\sin x_0\,\partial_0\) by `flat_bracket`. The associated spatial pulse is the boost translation \(U_t\) of the section space. We test proposed normal unitaries against the commuting Gaussian clocks \(R\).

## Four forward tests

For any pulse scale, let \(F,G\) be the scaled lapse labels. Write \(C=A^{-1}B^{-1}AB=(BA)^{-1}AB\) and \(e_A(w)=\|Aw-R_Fw\|\), with \(e_B\) defined using \(R_G\). Then `loops_le` gives

\[
 \|C^m v-v\|\le m D,\qquad
 D=e_B(v)+e_A(R_Gv)+e_A(v)+e_B(R_Fv).
\]

Indeed the one-step distance equals \(\|ABv-BAv\|\) by unitarity. Compare both orders to \(R_F R_Gv=R_G R_Fv\), then telescope. The only inputs are \(v,R_Fv,R_Gv\). No operator norm estimates, inverse pulse tests or control of the actual repeated states are required. For the word \(ABA^{-1}B^{-1}\), apply the result to the inverse pulses with negated labels (`inverse_word`).

## Detecting spatial motion

The profile \(p_v(s)=\|v(s)\|\) is the square root of the orbit probability density for unit vectors. This map is 1-Lipschitz in the Hilbert norms and ignores overall phase. For \(v\ne0\) and **every** \(t\ne0\),

\[
 d_t=\|p_{U_tv}-p_v\|_2>0.
\]

Otherwise the integrable density \(p_v^2\) has period \(t\). For \(t>0\), translation invariance would make the integral of \((\arctan s-\arctan(s-t))p_v(s)^2\) zero. The first factor is strictly positive. Negative shifts reduce to positive shifts by inversion. No moment of the orbit coordinate is assumed.

## Two independent consequences

* With \(F=f/\sqrt j,G=g/\sqrt j\), errors \(D_j=o(1/j)\) force \(C_j^j v\to v\) by `flat_repeated`. If even the output profiles converge to \(p_{U_t v}\), then \(j D_j>c\) eventually for every \(c<d_t\) by `repeated_floor`.
* With \(F=\varepsilon f,G=\varepsilon g\), let \(M_\varepsilon=\|p_{C_\varepsilon v}-p_{U_{\varepsilon^2}v}\|_2\). For every \(t>0\) and \(c<d_t/t\), `local_floor` gives \(M_\varepsilon+D_\varepsilon>c\varepsilon^2\) for all sufficiently small nonzero \(\varepsilon\). The proof telescopes only the known spatial group through \(\lfloor t/\varepsilon^2\rfloor\) steps, using strong continuity for the remainder. Thus simultaneous little-o vector accuracy in both tests forces \(v=0\) by `flat_local`.

The same choice \(c=d_1/2\) works for both lower bounds on the clock errors when the respective targets are met (`flat_clock_floor`). At least one of the four tests exceeds one quarter of the total lower bound at each such scale. The offending test can depend on the scale. The constant is state-dependent.

There is also an exact obstruction. If each pulse translates every input profile by a fixed amount, their commutator preserves the profile. This includes arbitrary fibrewise unitaries and the full family \(R_F U_a\). For any labels, boosts and number of repetitions, `act_separation` bounds the distance to \(U_tv\) below by \(d_t\), with no accuracy hypothesis.

These are conditional pulse tests at a fixed flat bracket. The local result needs no identification between bracket repetition and evolution of a dynamical metric. Neither test assumes a global group of ADM normal deformations.
