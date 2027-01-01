# The limit can change the cosmological term

Write \(V[f]\) for the smeared volume, \(s_k=\sin(kx^0)\), and \(p\)
for any polynomial wave on the smooth configuration space. Choose
\(\Lambda,\Lambda'\) independently. The same sequence
\[
 p_k=p+\frac{16}{3}(\Lambda'-\Lambda)V[s_k]^2p
\]
works for every lapse \(N\), every shift \(X\) and every interaction \(u\).
It has the limits
\[
 p_k\to p,\quad D_X p_k\to D_X p,\quad
 S(N,M)p_k\to S(N,M)p,\quad
 H_{u,\Lambda,N}p_k\to H_{u,\Lambda',N}p .
\]
Each limit holds after taking any fixed finite ordered list of smooth
configuration derivatives. This includes the empty list. The statements
hold pointwise on the whole smooth domain and in every sampled \(L^2\)
satisfying the [polynomial integrability assumption](HJMeasure-notes.md).
The construction even reproduces the three brackets evaluated using
\(\Lambda'\). For the mixed bracket the output Hamiltonian changes too.

[HJCounterterm.lean](HJCounterterm.lean) proves this in
`change_lambda`, `unchanged`, `same_brackets` and `combined`.
The coefficient follows from two identities. The normal multiplier
changes by \(2(\Lambda'-\Lambda)V[N]\), while the kinetic contact
contributes \(3V[N]/8\). [HJJetPolynomial.lean](HJJetPolynomial.lean)
extends the [derivative calculation](HJJetProbe-notes.md) from the constant
wave to every polynomial. See also [the pointwise argument](HJNonclosable-notes.md).

This is an obstruction to defining the mixed-Hessian prescription by
those limits. The classical parameter remains fixed throughout each
sequence. The result does not equate the physical predictions of theories
with different cosmological constants. Neither the convergence nor the
bracket tests control the coincident-point contraction continuously.
Stronger control of the diagonal, a new operator prescription or a
different representation would change the question.
