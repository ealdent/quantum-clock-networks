# Short-time orbit averages and the lower-bounded energy form

Import `SliceAverage` in `ADM.Slice.GroupLaw`. For `hu : GroupLaw U` and `hl : Lower U c`, put \(H=iU'(0)\) on its differentiability domain \(D\), and \(q(x)=\operatorname{Re}\langle x,Hx\rangle-c\|x\|^2\).

`SliceAverageBase` constructs `hu.avg x δ` in \(D\) for every Hilbert vector \(x\). For \(\delta>0\) it is
\[
 A_\delta x=\delta^{-1}\int_0^\delta U_sx\,ds,
 \qquad H A_\delta x=i\delta^{-1}(U_\delta x-x).
\]
`hu.energy_avg x δ` gives \(H A_\delta x=A_\delta Hx\) for \(x\in D\) by integrating the derivative of \(iU_s x\). Hence both the averaged vector and its energy vector converge in norm to their original values on \(D\). For fixed \(\delta\), averaging is a contraction and \(x\mapsto H A_\delta x\) is continuous.

`SliceAverageForm` proves `hu.avgForm_eq x c δ`,
\[
 q(A_\delta x)
 =-\frac{2}{\delta^2}\int_0^\delta
       \operatorname{Im}\langle x,U_sx\rangle\,ds
   -c\|A_\delta x\|^2.
\]
The sign uses the convention that the inner product is linear in its second argument. Symmetry moves the energy to the first slot. The imaginary part of \(\langle U_\delta x,U_sx\rangle\) is the negative of the original imaginary part evaluated at \(\delta-s\), giving the factor two. The identity yields nonnegativity, continuity in \(x\), and convergence to \(q(x)\) as \(\delta\downarrow0\) for \(x\in D\).

`SliceAverage` proves `hu.avgForm_le hl x hδ` for \(x\in D\), \(0<\delta\). Expand \(q(U_s x-y)\ge0\) with \(y=A_\delta x\). By symmetry and invariance this gives
\[
 2\operatorname{Re}\langle (H-c)y,U_sx\rangle\le q(x)+q(y).
\]
Averaging the left side gives \(2q(y)\), so \(q(y)\le q(x)\). This argument integrates only a bounded linear functional on the ambient space. No limiting form off \(D\) or regularity of a meter is assumed.
