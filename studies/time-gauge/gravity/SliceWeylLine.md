# Rational Bohr lines of the free neutral radiative system

Use `SliceWeylLineVanish` for the obstruction and `SliceWeylLine` for sharpness, in `ADM.Slice.Tidal.Fock.Line`. In the signed free-graviton space `Space`, let \(x,y\) be arbitrary vectors whose images under `toAmbient` lie in `neutral`. For every bounded complex-linear \(A\), `coefficient` is

\[
 B_T(\lambda)=\frac{1}{T}\int_0^T e^{i\lambda t}
  \langle U(t)x,A U(t)y\rangle\,dt .
\]

Here `flow` acts on a ket of energy \(E\) by \(e^{-iEt}\), and the inner product conjugates the first slot. The sign convention therefore detects \(E_y-E_x\).

`vanish` gives \(B_T(\lambda)\to0\) for every rational \(\lambda\notin 2\mathbb Z\), including both signs of the unit frequency (`unit` and `neg_unit`). In fact `off_gap` treats any real frequency outside the differences of neutral occupation energies. The vectors need neither finite energy nor finitely many particles. The operator need not preserve neutrality.

`component_sum` gives strong approximation by finite coordinate sums. Translation invariance kills every charged coordinate by a translation with phase \(-1\). For a remaining pair of components, the integral at nonzero detuning \(\omega=\lambda+E_x-E_y\) has magnitude at most \(2|\langle x,Ay\rangle|/(T|\omega|)\) for \(T>0\). The detunings can approach zero as the occupations vary. The passage to Hilbert sums uses the uniform estimate \(|B_T|\le\|A\|\|x\|\|y\|\) and applies `pass` separately in the two slots. No uniformly positive gap or absolute convergence of the double series is assumed.

`visible_iff` proves that the rational frequencies attainable with one neutral unit preparation and one fixed orthogonal projection are **exactly the even integers**. For a nonzero neutral gap, `realize_gap` prepares the equal superposition of the two eigenkets and projects back onto that same state. Its Bohr coefficient at the gap is \(1/4\). At zero frequency a stationary ket yields one.

This is a statement about a fixed bounded measurement, fixed initial vectors and infinite averaging time under the free massless torus flow. It permits finite-window approximations, carrier-dependent preparations and gaps converging to a forbidden rational value. It says nothing here about interactions or unbounded observables.
