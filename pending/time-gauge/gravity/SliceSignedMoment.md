# Endpoint moments and additive errors

Import `SliceSignedMoment`, namespace `ADM.Slice.Signed`. Let `p : Peak m a`
mean that the real continuous function a takes values in (0,1] and equals 1
somewhere on the compact support of the positive normalized mean m. Write

\[
M_n=m(a^n),\qquad Y_n(w)=m(w a^n),\qquad j_n(w)=(n+1)Y_n(w).
\]

* `p.M_pos`, `p.M_anti` and `p.M_mul i k` give positivity, monotonicity and
  \(M_iM_k\le M_{i+k}\). The last inequality follows by taking the mean
  in each variable of the product of the two same-sign power differences.
* `p.concentration` proves \(Y_n(w)/M_n\to0\) when w vanishes wherever
  a equals 1 on the support. For any \(0\le r<s<1\), the mean of
  \((a-s)_+\) is strictly positive by support, and \(M_n\) dominates
  that mean times \(s^n\). Thus the part below r has negligible mass.
  Compactness puts each fixed positive threshold of \(|w|\) below
  some such r.
* For `hw : ∀ ξ ∈ m.support, 0 < w ξ`, `p.bounds hw` and `p.j_bounds hw`
  give fixed positive lower and finite upper comparison factors with
  \(M_n\) and \((n+1)M_n\), respectively. Applying concentration to
  \(w(a^k-1)\) proves `p.Y_ratio hw k`, `p.M_ratio k` and
  `p.j_ratio hw k`, each with the earlier term divided by the later term.
* If eventually \(|b_n-j_n(w)|\le C M_n\), `p.relative_error hw hb`
  proves \(b_n/j_n(w)\to1\). The theorems `perturbed_pos`,
  `perturbed_bounds` and `perturbed_ratio` give eventual positivity,
  two-sided comparison and \(b_{n-k}/b_n\to1\) for each fixed k.

No endpoint atom, measure representation or countability of the label
space is required. The errors may change sign arbitrarily. A signed weight
whose positive and negative contributions cancel at the maximum need not
satisfy these positive-weight comparison bounds.
