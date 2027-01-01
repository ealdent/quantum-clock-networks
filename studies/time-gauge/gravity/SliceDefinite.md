# Strict positivity of the real multiplier block

Import `SliceDefinite`. In `ADM.Slice.Hardy`, `definite_of_real A a ha hp` proves
`Definite A` for a finite matrix of operators on `Shift.H`. Each entry acts as
multiplication by its corresponding real coefficient, with almost-everywhere
equality allowed separately for each input. The real quadratic form of \(a(r)\)
is strictly positive on nonzero real vectors at every \(r\).

`real_block_positive_ae A a ha hp z hz` needs the same positivity only almost
everywhere and gives strict positivity of the integrated real quadratic form on
every nonzero tuple of complex wavefunctions. For \(z(r)=v(r)+iw(r)\), the real
part of the pointwise form splits as
\[
 v(r)^\mathsf{T}a(r)v(r)+w(r)^\mathsf{T}a(r)w(r).
\]
The proof starts from the integrable pairings of the actual \(L^2\) vectors.
The finite family of action equalities then identifies their sum almost
everywhere. A zero integral forces both real vectors to vanish almost everywhere.

This uses no uniform lower spectral bound, matrix symmetry, or additional
measurability hypothesis on \(a\). It provides strict positivity for each
nonzero vector without asserting a bounded inverse.
