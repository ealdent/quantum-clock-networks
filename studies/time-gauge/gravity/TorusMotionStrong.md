# Strong momentum bounds on a fixed wave fibre

Import `TorusMotionStrong` for `ADM.Quantum.Motion.strong`. The theorem
takes `StrongData u K` and \(1\le K\). It gives one positive constant
\(C\) for the following estimates near \(\mathrm{center}(s)\).

Write \(X=\mathrm{waveQ}(d)\), \(V=\mathrm{freeP}(d)\),
\(B=\mathrm{waveP}(u,d)\), \(R=\mathrm{excess}(u,d)\), and
\(m=H^2(X)+M(V)=\mathrm{waveSize}(d)\). Here \(L,W,M\) are the
normalized scalar, vector and tensor \(L^2\) norms, and \(H^2(X)\)
denotes the sum \(M(X)+G(X)+J(X)\) used by `H2`. Then
\[
 M(B)\le C m,\qquad M(V)\le C\big(\sqrt R+H^2(X)\big).
\]
Throughout a neighborhood of \((\mathrm{center}(s),\mathrm{center}(s))\),
each pair \((d',d)\) with \(X'=X\) and \(V'=V\) satisfies
\[
 M(B'-B)\le C\,\|d'-d\|\,m.
\]
The second endpoint supplies the wave size. The proof includes coincident
states, zero waves and zero excess without division by any of these quantities.

## Inputs and the trace comparison

[TorusMotionStrongBase.lean](TorusMotionStrongBase.lean) defines the seven
local hypotheses. Write \(T=\mathrm{scalarTest}(u,d)\) and
\(S=\mathrm{scalarSource}(u,d)\). The identity `scalar_wave` gives \(B:T=S\).
The fields `absorbed`, `source`, `coeff` and `div` supply the corrected
momentum estimates, \(L(S)\le K H^2(X)\), arbitrary entrywise smallness of
\(T-I\), and \(W(\operatorname{div} B)\le K G(X)\).
For \(t=\|d'-d\|\), `coeff_diff` bounds the entries of \(T'-T\) by \(Kt\).
Given \(X'=X\), `source_diff` and `div_diff` bound the corresponding
differences by \(Kt H^2(X)\) and \(Kt G(X)\).
These hypotheses are inputs to the theorem. Their construction is separate.

[TorusMotionStrongPoint.lean](TorusMotionStrongPoint.lean) uses
`gauge_pair_cap` to compare two trace tests. If each entry of \(T-Q\)
has magnitude at most \(1/36\), then for any tensor \(Y\),
\[
 L(Q:Y)\le L(Y:T)+\tfrac14 M(Y).
\]
Take \(T-I\) entrywise bounded by \(1/72\). The comparison applies to
both \(Q=I\) and the homogeneous metric \(Q\) evaluated at `low d`.
For the latter, `low_tendsto` and `q_small` bound \(Q-I\) by \(1/256000\).

## Recovering the free momentum

With the homogeneous \(Q\), `gauge_recover` and the trace comparison give
\[
 M(B)\le 37 M(U)+2L(S)+\tfrac12 M(B)
 \quad\Longrightarrow\quad M(B)\le74 M(U)+4 L(S).
\]
Here \(U\) is the corrected momentum. For any \(\varepsilon>0\),
`Absorbed.choose` at tolerance \(\varepsilon/(74K)\) gives
\(74 M(U)\le 74K\sqrt R+\varepsilon\).
Removing the arbitrary error yields `Strong.recover`,
\(M(B)\le74K(\sqrt R+H^2(X))\).
Set \(\sigma=e^{-2d_1}\). The projection estimate
\(\sigma M(V)\le M(B)\) gives `Strong.free` after multiplication by
\(\sigma^{-1}\). The position term retains the second derivative in \(H^2\).

## A point and a difference

Choose \(A\ge K\) bounding \(\sigma\), its reciprocal and its local
Lipschitz constant. In `M_shifted` or `M_shifted_sub`, let \(Y\) be the
momentum under consideration and \(r\) the coefficient of \(V\).
Using the flat trace comparison in the shifted estimate and absorbing
\(M(Y)/2\) gives
\[
 M(Y)\le4\big(L(Y:T)+W(\operatorname{div}Y)+|r|M(V)\big).
\]
At a point, \(Y=B\) and \(r=\sigma\). Since \(G(X)\le H^2(X)\),
`Strong.point` gives \(M(B)\le8A m\).

For a difference, \(Y=B'-B\) and \(r=\sigma'-\sigma\) because \(V'=V\).
Use the moved test \(T'\) in the comparison. The exact identity
\[
 (B'-B):T'=S'-S-(T'-T):B
\]
puts the original momentum in the last term. Its norm is bounded by
\(9At\,M(B)\le72 A^2 t m\). The other terms together contribute at most
\(8Atm\) after the factor of four. Thus `Strong.difference` gives
\((8A+288A^2)tm\).
[TorusMotionStrong.lean](TorusMotionStrong.lean) uses the same constant
\(C=8A+288A^2\) for all three bounds since \(74AK\le C\).

## Verification

With the existing `TorusMotionAbsorbBase`, `TorusMotionComplement` and
`TorusMotionJoint` dependencies available on the Lean path, compile
`TorusMotionStrongBase`, `TorusMotionStrongPoint`, then `TorusMotionStrong`
in that order. Each was checked with
`lean -j2 --trust=0 -DwarningAsError=true -o Name.olean Name.lean`.
The public theorem audits report only `propext`, `Classical.choice` and
`Quot.sound`.
