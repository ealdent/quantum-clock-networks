# Exact rational gaps of neutral free gravitons

Import `SliceWeylParity`, namespace `ADM.Slice.Tidal.Fock.Parity`. Energies use the massless frequencies on the integer lattice in `SliceWeylFock`.

`gap_ne_one hμ hν` proves \(E(\mu)-E(\nu)\ne1\) whenever both charges vanish. More generally `rational_gap_of_eq` shows that any rational energy difference at *equal* charge belongs to \(2\mathbb Z\). The proof permits zero-momentum slots, which contribute neither energy nor momentum. Conversely `rational_gap_iff` realizes precisely \(2\mathbb Z\) as the rational gaps between neutral occupations without zero slots, by repeated pairs at \(\pm e_0\).

For momentum \(P\) put \(F(P)=\sum_iP_i\). A frequency \(\omega(P)=\sqrt{\sum_iP_i^2}\) is an algebraic integer, and \((\omega(P)^2-F(P))/2\) is an integer since \(n(n-1)\) is even. Under sums the cross term after halving is a product of algebraic integers. For \(d=E(\mu)-E(\nu)\) and \(Q=P(\mu)-P(\nu)\), `difference` therefore proves
\[
 d,\quad (d^2-F(Q))/2
\]
are algebraic integers. Every rational algebraic integer lies in \(\mathbb Z\). Thus if \(d\) is rational, \(d\) is an integer with \(d\equiv F(Q)\pmod2\). This argument uses the cached Mathlib result that a GCD domain is integrally closed.

The restriction is exact. It gives no positive separation of the neutral gap set from 1. For instance the occupation construction in `SliceWeylReserve` approaches that gap after subtracting the energy of its encoded vacuum. These theorems concern the free massless lattice dispersion and contain no interacting spectral hypothesis.
