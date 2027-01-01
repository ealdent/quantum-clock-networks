# Direct coherent quantization of the torus translation charges

Import `QuantumMoment`. In `ADM.Quantum.TorusQuantum`, fix a finite set
of wave sites \(S\), a `ScaleTT.Frame` \(b\), a positive shear width
\(\rho\), and any real log scale \(r\). The modes are
`Fin 5 ⊕ ScaleTT.Mode S`. Put \(\hbar=b.\mathrm{unit}^2>0\).

## Exact matrix

For each of the three axes \(j\), `momentKernel` uses the same decoder,
exponential and normalized derivatives as the scale Hamiltonian. Write
\(M_j=\mathrm{TorusModuli.moment}_j\). With outgoing occupation
\(\mu\) and incoming occupation \(\nu\), `entry_moment` gives
\[
  \mathrm{Bargmann.entry}\!\left(
    z\mapsto e^{\mathrm{radial}(z)} M_j(\mathrm{decode}_{b,\rho,S}(z)),
    r,\mu,\nu\right)
  =\begin{cases}
     -\hbar\,\mathrm{momentum}(\mu)_j & \mu=\nu,\\
     0 & \mu\ne\nu.
   \end{cases}
\]
This holds for arbitrary finite multisets, before any degree cutoff or
neutral projection. Even a diagonal entry vanishes if its momentum
component is zero (`entry_moment_ne_zero_iff`). There is no additive
vacuum term.

At each site the circular decoder gives
\[
  q_0p_1-q_1p_0=-\hbar\bigl(|z_{+}|^2-|z_{-}|^2\bigr),
\]
where \(+\) is `true` and \(-\) is `false`. The minus sign follows from
the second momentum quadrature. The two wave width factors cancel.
The five shear modes contribute zero to the classical moment but remain
in the exponential and in the equality test on occupations.
`circular_angular` and `moment_decode` prove these statements directly.

## From derivatives to occupations

The generic lemmas are in `ADM.Quantum.Bargmann`.

1. `QuantumMomentEuler` proves `jet_euler`. Commuting the derivatives
   of a word through \(z_i\partial_{z_i}\) counts its incoming occurrences
   of \(i\). The conjugate Euler operator counts outgoing occurrences.
2. `QuantumMomentKernel` differentiates \(K=e^{\sum_i |z_i|^2}\).
   Both Euler operators give \(|z_i|^2K\), so a nonzero jet requires
   equal counts at every mode. Adding a matched pair at \(i\) multiplies
   a diagonal jet by \(1+\mu_i\). Starting at \(K(r,0)=1\) gives
   \(\prod_i \mu_i!\), exactly the squared normalization.
   `jet_coherentUnit` holds in every derivative order and
   `entry_coherentUnit` is the identity matrix.
3. `QuantumMomentNumber` proves `entry_coherentNumber` for arbitrary real
   coefficients \(a_i\). The kernel \(K\sum_i a_i|z_i|^2\) has diagonal
   \(\sum_i a_i\mu_i\) and zero off the diagonal. `QuantumMomentEntry`
   specializes this result to the decoded torus charges.

## Joint kernel at finite cutoff

`momentOp` applies `ScaleQuantum.hamiltonian` to the jet entries on
**all** columns of degree at most \(n\). For either nonzero branch
\(c\), put \(A=\mathrm{model}\ b\ \rho\ hc\ S\), where \(hc:c\ne0\).
Theorems `momentOp_eq` and `moment_joint_kernel` give
\[
  \widehat M_j(r)=-\hbar\,A.\mathrm{chargeOp}(n,j),\qquad
  \bigcap_j \ker \widehat M_j(r)=A.\mathrm{chargeKernel}(n).
\]
The second equality is an equality of submodules and uses \(\hbar>0\).
By `Bargmann.Model.range_zeroExtend` this subspace is precisely the
image of the neutral slice. For a full solution, `physicalKernel_moment_iff`
identifies membership in the physical kernel with the three moment tests
at any one chosen scale. For a differentiable history,
`simultaneous_moment_iff` requires both the full scale equation and those
tests, and obtains a unique neutral solution agreeing by zero extension at
every scale.

The coefficient identity is global for the polynomial moment map. Its
classical interpretation as the residual constraints of the reconstructed
ADM fields uses the chart domain of `TorusModuli.Chart.shift` and
`TorusModuli.Chart.vacuum_iff`. The operator and history results are at
finite site and occupation cutoffs. They do not establish an infinite-cutoff
operator, convergence of dynamics or quantization of general local ADM
constraints before reduction.
