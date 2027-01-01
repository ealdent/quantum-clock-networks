# Kinetic Taylor term at moving homogeneous data

Import `TorusMotionTaylor`. The main namespace is `ADM.Quantum.Motion`. For an actual atlas \(u\), let \(z=u.\mathrm{core}(d)\), \(z_0=u.\mathrm{core}(\mathrm{low}(d))\), \(X=\mathrm{waveQ}(d)\) and \(P=u.P(\mathrm{low}(d))\). The function `remainder u d` is exactly the averaged `restK` summand of `excess_identity` before multiplication by the overall scale and \(\theta\).

The finite matrix function is
\[
 F(q,P)=(\det q)^{-1/2}
   \left[P:(qPq^{\mathsf T})-\tfrac12(q:P)^2\right].
\]
On a neighborhood of \((I,0)\) its determinant argument stays positive. At each spatial point, `Taylor.rest_gap` identifies the actual remainder with
\[
 R_F(a,h)=F(a+h)-F(a)-DF(a)h,\qquad
 a=(q_0,P),\quad h=(X,0).
\]
The proof uses the unrestricted symmetric metric variation in `slopeK_jet` and uniqueness of the derivative. It includes the derivative of inverse volume. No formal series is used.

`Taylor.gap_lip` proves
\[
 |R_F(a,h)-R_F(b,h)|\le K\|a-b\|\|h\|^2.
\]
Local Lipschitz continuity of \(D^2F\) follows from \(C^3\). Apply the mean value bound first to \(DF(a+\cdot)-DF(b+\cdot)\) on the ball of radius \(\|h\|\), then to the first-order remainder of \(F(a+\cdot)-F(b+\cdot)\). The same displacement in both terms is essential.

`Taylor.remainder_lip_low` uses uniform spatial chart estimates and \(\|\operatorname{eval}_x X\|_\infty^2\le (X:X)(x)\). Near the central state, for any two atlas inputs with identical \(X\), it gives
\[
 |\mathrm{remainder}(d)-\mathrm{remainder}(e)|
 \le K \|\mathrm{low}(d)-\mathrm{low}(e)\|\, M(X)^2.
\]
Here \(M\) is normalized tensor \(L^2\). `remainder_lip` gives the requested version with the full input norm and \(G(X)^2=\|\nabla X\|_2^2\), using the zero average and Poincaré. The two inputs may have different free wave momenta. The constants require no mode cutoff.

`remainder_momentum` compares with the same scale and metric after erasing all free momenta. The exact homogeneous momentum vanishes at the latter low data by `Osgood.Static.momentum_zero`. This yields \(K\|p_{\rm hom}\|M(X)^2\), where \(p_{\rm hom}\) is the input shear momentum. `remainder_small` consequently gives \(\varepsilon G(X)^2\) for every positive tolerance after shrinking the neighborhood. These estimates control one summand of the excess energy. They require the atlas near its central state and supply no comparison for the other summands.

All five modules were checked individually with Lean 4.24.0, `--trust=0 -DwarningAsError=true -j2`. Their theorem audits use only propositional extensionality, classical choice and quotient soundness.
