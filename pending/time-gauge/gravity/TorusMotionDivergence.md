# Divergence of the momentum wave

The exact centred flux identity `divergence_wave` gives
\(\operatorname{div} B = \tfrac12 b\,S(P,X)\) for the momentum wave \(B\). Here \(b\) is the inverse
metric, \(P\) is the full shifted momentum and \(X\) is the position wave.
Centring subtracts the spatial mean and contracts the normalized scalar
\(L^2\) norm. Each of the two contractions in a source component costs
at most \(9nG(X)\) when the entries of \(P\) are bounded by \(n\).
The second contraction has coefficient two. Summing over the three
columns and bounding the vector norm by three times the component bound
gives \(W(A S(P,X))\le 243mnG(X)\) for an entrywise bound \(m\) on \(A\).

For `divergence_small`, shrink the neighborhood so the bounds on \(b,P\)
are \(2,\varepsilon/243\). For `divergence_diff`, fix only \(X\) and split
the difference before taking norms.

\[
 b_1 S(P_1,X)-b_2 S(P_2,X)
 = (b_1-b_2) S(P_1,X)+b_2 S(P_1-P_2,X).
\]

With entrywise bounds one on \(P_1\) and two on \(b_2\), the local
Lipschitz constants \(L_b,L_P\) for \(b,P\) give \(K=243(L_b+2L_P)/2\).
The argument includes coincident states and zero waves. It imposes no
translation charge condition and allows different momentum waves.
