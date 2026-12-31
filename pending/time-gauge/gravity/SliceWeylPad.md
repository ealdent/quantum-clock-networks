# Neutral occupations for signed energy corrections

`SliceWeylPad` imports the construction and energy identity in `SliceWeylPadBase` and `SliceWeylPadEnergy`. The namespace is `ADM.Slice.Tidal.Fock.Reserve`. It uses the free radiative occupation energy and integer weights of `SliceWeylExtrapolate`.

Fix an order \(m\), a finite alphabet \(s\) of momentum charges, and a positive integer carrier scale \(R\). Set \(q=\mathrm{spacing}(m)\), \(w_i=\mathrm{weights}(m,q,i)\) and \(L_i=(q/i)R\) for \(1\le i\le m\). Division is exact by `spacing_dvd`. For each letter \(D\in s\), component \(j\), and \(i\), add \(|w_i|\) copies of the four-quanta block
\[
 \mathrm{pair}(L_i,j,n)+\mathrm{pair}(L_i,j,-n).
\]
It has zero charge and energy \(4L_i+2(\sqrt{L_i^2+n^2}-L_i)\). Each constituent has a transverse component of magnitude \(L_i\ge R\), regardless of \(D\). Thus `pad_charge`, `pad_width` and `pad_noZero` hold without a bound on the charge. The count `pad_card` is \(12\,|s|\sum_{i=1}^m|w_i|\), independent of \(P\) and \(R\).

For the baseline choose \(n=D_j\) when \(w_i\ge0\), and \(n=0\) otherwise. `basePad` is the energy of this actual occupation. `pad m R s P` swaps these choices for the selected letter \(D=P\) alone. For \(P\in s\), `pad_total` gives exactly
\[
 \operatorname{total}(\mathrm{pad}(m,R,s,P))=
 \mathrm{basePad}(m,R,s)-\sum_{j=0}^2\sum_{i=1}^m
 2w_i(\sqrt{L_i^2+P_j^2}-L_i).
\]
The signs come from differences between occupations with nonnegative multiplicities. `Pad.blocks_bound` bounds both totals by `padBudget m s` times \(R\) for every \(R\ge1\), using \(\sqrt{L^2+n^2}\le L+|n|\). `pad_bound` and `basePad_bound` expose this as existence of a positive uniform constant. Neither this constant nor the particle count is claimed to stay small as order or alphabet size grows.

These lemmas supply the exact occupation contribution to an extrapolated six-carrier code. Injectivity of the combined encoding, the asymptotic error order and its dynamical consequences require separate arguments.
