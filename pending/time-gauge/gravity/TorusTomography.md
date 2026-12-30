# A finite measurement criterion for a whole clock interval

`TorusTomography.lean` imports the development in `ADM.Quantum.TorusTomography`. It uses the unitary path and the rank-one Born probabilities of `TorusRead`. Let \(A.H(t)\) be a norm-continuous path of bounded self-adjoint operators on a complex Hilbert space \(E\). Write \(U(r,t)\) for its propagator at real rate \(\kappa\ne0\) and fix \(s\in I=[l,h]\).

A probe consists of a unit preparation \(x\) at \(s\) and the projector onto a unit vector \(p\). Its yes probability at \(t\) is
\[
 f_{p,x}(t) = |\langle p,U(s,t)x\rangle|^2 .
\]
Both vectors may be required to belong to any **fixed dense complex subspace** \(D\) of \(E\). No separability hypothesis is required.

## Exact criterion

For \(l<h\), `criterion` proves that the following two conditions together are necessary and sufficient.

* `Active` means that at every \(t\in I\) some pair of orthonormal vectors \(p,q\) has \(\langle p,A.H(t)q\rangle\ne0\).
* `NoReturn` means that for no \(r<t\) in \(I\) is \(U(r,t)\) a scalar multiple of the identity.

The conclusion `Resolves` is the existence of one finite family \(P\) of probes in \(D\) and one \(\delta>0\) with
\[
  \max_{w\in P}|f_w(r)-f_w(t)|\ \ge\ \delta\,|r-t|
  \quad(r,t\in I).
\]
The family and the preparation time are fixed for the entire interval. The probe that witnesses a particular inequality can depend on the pair of times.

For sufficiency, a nonzero off-diagonal coupling supplies a balanced preparation with nonzero probability slope. Backward transport puts the launch at the fixed origin \(s\). If a propagator could not be detected by any unit vector's survival probability, equality in Cauchy–Schwarz would make it preserve every ray, hence scalar. Continuity permits replacing both vectors by normalized elements of \(D\) while retaining the strict inequality. Around points of the diagonal of \(I^2\), a continuous nonzero derivative gives a linear separation bound by the mean value theorem. At all other points continuity suffices. A finite subcover and a minimum give `finite_lock`.

Conversely, a scalar propagator gives identical tables. For finite \(P\), `Resolves.speed` shows that some probe at each point, including endpoints, has absolute slope at least \(\delta\). Subtracting the component of the transported state along its detector gives an orthogonal vector. Hermiticity makes the subtracted component contribute zero to the probability slope, so the remaining coupling is nonzero.

## Stability and one inverse

For \(M\ge\sup_{t\in I}\|-i\kappa A.H(t)\|\), suppose another path \(B\) satisfies \(\sup_I\|B.H-A.H\|\le\varepsilon\). `probability_error` and `Resolves.perturb` bound the loss in the separation constant by
\[
 2|\kappa|\big(1+2M(h-l)\big)\,\varepsilon .
\]
This follows by bounding the derivative of the probability difference with the propagator comparison estimates, then applying the mean value theorem. A uniform probability error by itself would give no control for nearby times. `global_clock` supplies a positive radius preserving \(\delta/2\), and `global_cutoffs` gives that same conclusion for every sufficiently close member of a uniformly convergent family.

Write \(F_A(t)=(f_w(t))_{w\in P}\). The fixed decoder is
\[
  D_A(y)=\inf_{r\in I}\left(r+\|y-F_A(r)\|_\infty/\delta\right).
\]
`Resolves.decode_exact` gives \(D_A(F_A(t))=t\) and `decode_bound` gives Lipschitz constant \(1/\delta\). Even using this unchanged decoder on a perturbed path, `Resolves.decode_perturbed` gives
\[
 |D_A(y)-t|\le
 \frac{\|y-F_B(t)\|_\infty+2|\kappa|\varepsilon |t-s|}{\delta}.
\]

The argument is existential. It provides no numerical probe count, sensitivity or shot budget for a given Hamiltonian. The observables are probabilities from separately prepared experiments. The projectors need not commute. Exclusion of projective returns concerns the entire propagator, so individual rays may still return. The physical application must establish the two path hypotheses independently.
