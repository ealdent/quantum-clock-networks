# A moving Heisenberg observable has a nonzero velocity commutator

`ADM.Slice.view A h Y t` is \(X(t)=U(t,0)^*YU(t,0)\) using
`TorusUnitary.Path` and rate \(h^{-1}\). For a fixed bounded operator
\(Y\), `view_deriv` proves the derivative in operator norm,
\[
  \dot X(t)=\frac{i}{h}U(t,0)^*[A.H(t),Y]U(t,0).
\]
This is `velocity A h Y t`. No derivative of the Hamiltonian is used.

For \(h>0\) and self-adjoint \(Y\), `velocity_bound` applies `landau`
to the transported Hamiltonian and observable at a single time.
`drift_point` finds a time \(r\) between \(0\) and \(t\) such that
\[
  h\|X(t)-Y\|^2\le 2|t|^2\|A.H(r)\|\,\|[X(r),\dot X(r)]\|.
\]
The proof maximizes the continuous speed on that interval, then applies
the norm mean value inequality. Both factors on the right are evaluated
at the same witness, including for negative times.

`drift_witness` replaces the Hamiltonian norm by any uniform bound \(C\)
on that interval. `drift` also uses a uniform commutator bound \(b\),
giving \(2|t|^2 Cb\) on the right. `drift_zero` proves \(X(t)=Y\)
when the observable commutes with its velocity throughout the interval.

The observable has no explicit time dependence. Applying the conclusion
requires operator identities or operator-norm estimates on the full
space under consideration. A single vanishing expectation does not
suffice.
