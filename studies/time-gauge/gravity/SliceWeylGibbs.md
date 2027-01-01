# Thermal trace on radiative graviton occupations

For every fixed inverse temperature \(s>0\), `ADM.Slice.Tidal.Fock.Thermal.summable` proves
\[
  \sum_{\mu\, :\, \neg\mathrm{HasZero}(\mu)}
       e^{-s\,\mathrm{total}(\mu)} < \infty .
\]
The sum runs over all occupations of both polarizations, with all signed momenta except zero, including the vacuum and every total charge. The proof uses the actual dispersion \(\omega(k)=\sqrt{\sum_j k_j^2}\).

`SliceWeylGibbsModes` proves summability of the one-particle weights \(w(k)=e^{-s\omega(k)}\) by comparison with the product of three two-sided geometric series. The code decodes each label before computing its momentum. The one-particle majorant counts the zero labels once each, which only increases the bound by a finite amount.

`SliceWeylGibbs` embeds any finite radiative sample in a finite downward-closed energy window. Fix a mode \(k\) occurring there. Removing one copy injects occupations containing it into the window. Their weighted sum is at most \(w(k) Z\), where \(Z\) is the whole window sum. The window with that mode forbidden therefore has sum at least \((1-w(k))Z\). For every occurring mode the unit energy gap gives
\[
  \frac1{1-w(k)}\le \exp\!\left(\frac{w(k)}{1-e^{-s}}\right).
\]
Iterating until only the vacuum can remain gives `trace_bound`, the finite-sample estimate
\[
  Z\le \exp\!\left(\frac{\sum_k w(k)}{1-e^{-s}}\right).
\]
`bounded` packages this as a cutoff-independent constant. The proof supplies finiteness for each positive \(s\) and makes no claim about optimal high-temperature asymptotics. Allowing arbitrary occupation of a zero mode would invalidate finiteness.
