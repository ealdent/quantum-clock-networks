# Six projective readings recover the signed frequency and both times

Import `TorusGravitonEdgeInvert` and open `ADM.Quantum.Osgood.Pair.Edge`.
For the real transfer from \(x\) to \(t\), each reading is the complex
number \((Q+iP)/(Q-iP)\) evaluated on the output pair. `SamePhase k x t l y u`
compares two transfers on the three inputs \((1,0),(0,1),(1,1)\).

Write \(\theta=k(e^{-x}-e^{-t})\) and \(\phi=l(e^{-y}-e^{-u})\).
For nonzero real \(k,l\) with \(|\theta|,|\phi|<\pi/2\), `identify`
proves that all six readings agree at the fundamental and doubled
frequencies if and only if
\[
 (k,x,t)=(l,y,u) \quad\text{or}\quad (x=t\ \land\ y=u).
\]
The angle restriction applies only to the fundamentals. Either time order
is allowed. When both durations vanish, both transfers are identities
for every frequency, so the coincident endpoints can differ between runs.

## Why the signs are determined

`SamePhase.transfer_sign` shows that each pair of transfers agrees up to
one overall sign. The relative matrix preserves both coordinate lines,
so it is diagonal. Preserving the line through \((1,1)\) makes the two
diagonal entries equal. The determinant is one, so each entry is \(1\)
or \(-1\).

Let \(a_j,c_j\) be the first column at \(jk\) for \(j=1,2\). Then
\[
 c_1=-e^{x+t}\sin\theta,\qquad c_2=2\cos\theta\,c_1,\qquad
 \cos\theta\,a_1-a_2=e^{x-t}\sin^2\theta.
\]
Inside the window, \(c_1=0\) occurs exactly at zero duration. Otherwise,
the positive ratio \(c_2/(2c_1)\) forces the two comparison signs to
agree and fixes the cosine. The strictly positive last expression forces
the common sign to be \(+1\) and determines \(x-t\). The magnitude of
\(c_1\) determines \(x+t\) since the cosine fixes \(|\sin\theta|\).
These give the ordered endpoints. The signed \(c_1\) then fixes
\(\sin\theta\), hence \(\theta\) by injectivity on the window.
Dividing by \(e^{-x}-e^{-t}\ne0\) recovers \(k\).

This is an exact equality result. It gives no error bound for noisy
measurements near zero duration or at the edges of the angle window.

## Verification

With `TorusGravitonEdgeFlowBase` and its dependencies on `LEAN_PATH`,
Lean 4.24.0 accepted `TorusGravitonEdgeInvertRays` followed by
`TorusGravitonEdgeInvert` using `-j2 --trust=0 -DwarningAsError=true`.
Both theorem dependency reports list only `propext`, `Classical.choice` and `Quot.sound`.
