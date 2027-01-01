# Positive-energy localization at inverse-resolution cost

Import `SliceHardyLocalize`. All public results below are in `ADM.Slice.Hardy`.
Write \(H\) for the generator `GroupLaw.energy flow`, \(U_t\) for the restricted
flow, and \(J\) for `embed`. Frequencies are angular frequencies.

## A single packet for every translated window

For norm error \(\alpha>0\) and window half-width \(\delta>0\), put
\[
  B(\alpha)=5+8/\alpha.
\]
`localize_band hα hδ` constructs a unit \(x\in D(H)\) and a single unit vector
\(\xi\) on the full line. For every real \(t\) the packet obeys
\[
 \mathrm{supp}\,\widehat{J U_t x}\ \subset\
  [1/\delta,B(\alpha)/\delta],\qquad
  1/\delta<\langle H\rangle_x<B(\alpha)/\delta,\quad
  \|Hx\|\le B(\alpha)/\delta.
\]
The translate \(\xi_t(r)=\xi(r-t)\) is supported in \([t-\delta,t+\delta]\)
and \(\|JU_t x-\xi_t\|<\alpha\). Thus neither the state nor its frequency
band needs to be selected according to the unknown reading. Support statements
are almost everywhere. Compact time support belongs to the comparison vector.

`localize_frequency` and `localize` give the scaled and existential forms of
the estimate. `localize_mass` proves a direct leakage bound for the time
distribution on the line,
\[
 \int_{\lvert r-t\rvert>\delta}|J U_t x(r)|^2\,dr\le\alpha^2.
\]

## Where the constant comes from

1. `Tent.normalized` averages the unit pulse on \([-1,0]\) over translations
   in \([0,1]\). Its support is in \([-1,1]\). Before normalization its inner
   product with the unit-height indicator on \([-1,1]\) is one. The norm
   is therefore at least \(1/\sqrt2\). The orbit derivative is the difference
   of the two endpoint pulses. They are orthogonal, so its norm is \(\sqrt2\).
   Normalizing gives derivative norm at most two.
2. `Tent.approximate` truncates the Fourier transform to \([-R,R]\) with
   \(R=2+4/\alpha\). The omitted norm is bounded by \(2/R<1\) via the exact
   velocity multiplier. Renormalization gives error at most \(4/R<\alpha\).
3. `localize_template` boosts both vectors by \(R+1\). The resulting positive
   band is \([1,2R+1]\). The comparison vector keeps its compact time support.
   `localize_band` dilates by \(\delta\) and translates both states. The strong
   domain, norm and expectation bounds follow from `SliceHardyBudget`.

## Necessary costs

`discriminate x hn hA s t` is valid for every contraction \(A\) on the positive
sector. It bounds the **complex** expectation difference. If \(\nu\) is its
modulus, then
\[
  \nu^2\le 8|t-s|\,\langle H\rangle_x.
\]
`discriminate_real` specializes to the real part, including a binary effect.
`discriminate_form` only requires a finite first spectral moment. The estimate
combines the norm distance bound for a contraction with `flow_speed_moment`.

There is also a detector-independent converse. `localize_bound` shows that any
state meeting the norm localization requirement must satisfy
\[
  \delta\langle H\rangle_x\ \ge\
  \tfrac14\big(\max(0,\sqrt2-2\alpha)\big)^2 .
\]
Indeed, the comparison packets at \(-\delta,\delta\) have disjoint interiors,
so their distance is \(\sqrt2\). `localization_cost` covers the first-moment
domain as well. For fixed \(\alpha<1/\sqrt2\) the inverse-resolution energy
order is therefore necessary and sufficient. The dependence on \(\alpha\)
and numerical constants are not claimed optimal. The energy generates time
translations in this model. No equality with the Einstein Hamiltonian is assumed.
