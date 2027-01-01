# Which spatial shifts act on polynomial states?

Import `SplitSpatial`. The theorems are in `ADM.SplitWick.Domain.Spatial`.

## Classification

For every smooth real periodic vector field \(X\) and every finite complex occupation polynomial \(v\), `shift_iff` proves

\[
  \operatorname{BoundedColumn}(W.\mathrm{form}(\mathrm{shift}\ X),v)
   \quad\Longleftrightarrow\quad v=0\quad\text{or}\quad
     X^i=\langle X^i\rangle\,1\ \text{for all }i .
\]

Boundedness here means a constant \(D\) exists with \(|B(u,v)|^2\le D\langle u,u\rangle\) for every polynomial test \(u\), using the factorial inner product. A Hilbert vector representing the column must satisfy this estimate. For a translation, `generator_matrix` supplies such a vector in the polynomial core itself. Thus the equivalence also decides representability. In particular `vacuum_iff` gives the same classification at the vacuum, and `generator_vacuum` gives zero there for every translation. The argument uses the full symmetric projection of the nine ordered raw slots and the normalization \(s^2=1/2\).

## Why a nonconstant shift fails

1. The classical shift is homogeneous quadratic. In a matrix element with two new quanta outside every occupied frequency of the input, these two quanta exhaust the degree. The kernel must copy the original occupation unchanged (`new_particles`). Given a nonzero coefficient of \(v\), Bessel summability forces the corresponding two-creation coefficients to tend to zero in the frequency tail.
2. Take a real packet \(u\) and a constant raw tensor \(A\). Write \(Q_A=S(Au)\) for its symmetric part. Polynomial continuation of \(P=r Q_A\) to \(r=i\) gives the pure creation response \(i\langle Q_A:\mathcal L_X Q_A\rangle\) (`creation_response`). Boundedness of the column makes this tend to zero for every escaping packet, with uniformly bounded coefficients and support size (`response_decay`).
3. Polarize in \(A\) between the identity and a single ordered matrix unit \(E_{ij}\). Integration by parts replaces the adjoint of the Lie derivative by minus the momentum density variation. The transport derivatives of \(u\) cancel. The mixed response is exactly
   \[
       \left\langle
       \left[2(\partial_i X^j+\partial_j X^i)-\delta_{ij}\operatorname{div}X\right]u^2
       \right\rangle
   \]
   by `mixed`. For each fixed Hartley wave \(g\), polarize again using each carrier \(a_n=\cos(nx_0)\), \(b_n=\sin(nx_0)\) and its product with \(g\). Their squares sum to one. Completeness forces every bracketed entry to vanish (`quadratic_complete`).
4. Taking the trace in dimension three gives zero divergence. The resulting skew Jacobian has zero spatial derivatives by commutation of the partial derivatives. Periodicity makes each constant derivative zero. Thus \(X\) is a translation (`rigid`).

## Actual action of a translation

Let \(Q_a\) be one projected tensor Hartley wave and \(K_{ab}=\langle Q_a:\mathcal L_X Q_b\rangle\). The checked matrix is skew. Differentiating one Hartley factor reverses its signed frequency and multiplies by that frequency. Continuum orthogonality follows by taking the limit of the exact discrete dual identity. Hence each column of \(K\) has finite support.

In the substituted Wick symbol the two-creation and two-annihilation terms cancel by skewness. The remaining operator is

\[
  G_X v = i\sum_{a,b} K_{ab}\, z_a\,\partial_{z_b} v.
\]

`Translation.stable` proves that the finite sum is unchanged once the mode set contains the input frequencies and their single-coordinate sign reversals. `generator` is a linear endomorphism on all polynomial states, and `generator_symmetric` verifies symmetry on this common domain.

The finite sums in this last step are restrictions of the **continuum symbol** to external Hartley modes. The argument does not claim convergence of the original lattice operators in Hilbert norm, classify infinite-support inputs, or establish self-adjointness of the translation generators.
