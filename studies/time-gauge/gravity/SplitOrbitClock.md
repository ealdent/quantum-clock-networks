# A continuous covariant representation over the boost orbit

Import `SplitOrbitClock` and use `ADM.Split.Finite.GNS.Orbit`. Write Lₐ for `(Boost.coords a).lapse`, the pullback of a lapse with weight −5. The section space is H = L²(ℝ, ds, K), with Lebesgue measure and the completed Gaussian space K. Its two unitary actions satisfy

\[
  (U_a v)(s)=v(s-a),\qquad (R_f v)(s)=T_{L_{-s}f}v(s).
\]

These equalities hold almost everywhere for each input. The shift preserves null sets, so the covariance proof may use the second identity at s−a. It gives the exact operator law \(U_a R_f=R_{L_a f} U_a\). The combined operators \(R_f U_a\) compose according to \((f,a)(g,b)=(f+L_a g,a+b)\). Both labels can be recovered uniquely. For the lapse label, localized sections and continuity recover the fibre operator at zero. For the boost parameter, the constant lapse transforms to a value \(e^{5a}\) at the fixed point.

The density \(\rho_s\) is the volume of the actual metric obtained by transporting a flat ADM configuration. The map `carry s` identifies the fibre action with \(\operatorname{clockStep}(\rho_s,f)\) for every s. The volumes are pairwise distinct. This pointwise identification does not embed any single positive-volume sector into H with its original lapse labels. Such an embedding would contradict strong continuity of the translating unitaries by `Contains.discontinuous`. A vector fixed by all translations is zero.

The translation action is jointly continuous in its parameter and input vector. The same holds for the lapse paths \(R_{t f}\) and \(R_{L_t f}\). For countably generated filters, `R_tendsto` uses convergence of lapse differences in the weighted variance at almost every s. Dominated convergence applies to the squared section norm. No common bound on the weights over the noncompact orbit is needed.

For the flat ADM shift \(X=\beta(1,\cos x_0)=-\sin x_0\,\partial_0\), the group commutator has the strong limit

\[
 U_t R_{f/t} U_{-t} R_{-f/t}
   =R_{(L_t f-f)/t} \longrightarrow R_{\operatorname{lapseRate}(X,f)} .
\]

Here \(f/t\) denotes scalar multiplication by \(t^{-1}\) for nonzero t. The limit follows from exact covariance and the weighted variance estimate for the lapse difference quotient. The result concerns bounded unitaries for one spatial subgroup. It leaves domains of unbounded generators and representation of the full spatial diffeomorphism group open.
