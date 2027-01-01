# A geometric clock on the homogeneous Einstein solutions

Import `TorusRicci` and open `ADM.Quantum.TorusAtlas.Homogeneous.Einstein`.
The theorem `einstein_clock` starts with a log scale \(s\), a branch \(c\ne0\),
one of the five shear directions and a tolerance \(\delta>0\). It constructs
an atlas, gauge, kick \(0<|p|<\delta\) and an open interval with a smooth
vacuum solution. The metric shear changes strictly. A second reading made
from each individual canonical slice measures **exact proper duration**.
Its difference between two slices equals the maximum over future causal
paths with free endpoints on those slices.

## From the atlas to curvature

The input to `ricci_eq` is any actual `Homogeneous.Trajectory` and a normalized
gauge in that atlas. The spatial shift vanishes by homogeneity and gauge
uniqueness. The signed lapse \(N\) is spatially constant and \(cN<0\).
Write \(q\) for the spatial metric, \(v=\sqrt{\det q}\),
\(P\) for the physical momentum density after restoring the volume term,
and \(\Lambda=3c^2/16\). Set
\[
 L=Pq,\qquad K=v^{-1}(L-\tfrac12\operatorname{tr}(L)I),\qquad
 S=\operatorname{tr}K=-\frac{\operatorname{tr}(Pq)}{2v}.
\]
The three-dimensional Ricci tensor vanishes. `actual_piRate` uses the
original ADM force tested against all smooth symmetric tensors, including
the difference between the candidate and actual forces. Positivity of
the spatial integral of its square gives pointwise equality. With a dot
for the given log-scale parameter, `on_path` and `Slice.Canonical` give
\[
 \dot q=2NqK,\quad \dot P=-2NKP-2N\Lambda v q^{-1},\quad
 \dot{(v^{-1})}=-NSv^{-1},\quad \operatorname{tr}(K^2)=S^2-2\Lambda.
\]
In particular \(\dot L=-2N\Lambda v I\) and
\(\dot K=N(\Lambda I-SK)\). This reasoning imposes no simultaneous
diagonalization of \(P\) and \(q\).

The components of the reconstructed line element in the time and three
periodic covering coordinates are \(\operatorname{diag}(-N^2,q)\).
`reciprocal` checks the inverse on both sides. `coefficients` computes
the Christoffel symbols by differentiating the metric. The only possibly
nonzero ones are
\[
 \Gamma^0_{00}=\dot N/N,\qquad \Gamma^0_{ij}=(qK)_{ij}/N,\qquad
 \Gamma^i_{0j}=\Gamma^i_{j0}=NK^i{}_j.
\]
`riemann` uses equality on a neighborhood when differentiating the
connection. The contraction \(R_{\mu\nu}=R^\alpha{}_{\mu\alpha\nu}\)
then yields \(R_{00}=-\Lambda N^2\), \(R_{0i}=R_{i0}=0\) and
\(R_{ij}=\Lambda q_{ij}\). These identities hold pointwise throughout the
interval, before any change of time coordinate.

For the more specific `Clock` solutions, `non_scalar` rules out \(K=rI\).
Such a rate would produce only a rescaling and force the shear speed to
vanish. The spatial components of the spacetime curvature are
\(K^i{}_k(qK)_{jl}-K^i{}_l(qK)_{jk}\). Agreement with constant curvature
\(\Lambda/3\) on every such component would force all second minors of
\(K\) to be those of a scalar matrix and hence force \(K\) itself to be
scalar. Thus `tidal_ne` detects a departure from de Sitter curvature
at every event despite spatial flatness.

## What the clock measures

The trace obeys \(\dot S=N(3\Lambda-S^2)\). For
\(A=K-SI/3\), self-adjointness in the positive spatial metric and
\(A\ne0\) give
\[
 0<\operatorname{tr}(A^2)=\tfrac23(S^2-3\Lambda).
\]
`Slice.Canonical.expansion_gap` proves this positivity by factoring the
metric in a Euclidean frame at the event. No continuous frame choice is
needed. Both logarithms in `clockValue` therefore have nonzero arguments,
and the branch orientation fixes the sign.
\[
 T=\frac{2}{3|c|}\left(\log|S-3c/4|-\log|S+3c/4|\right),\qquad
 \dot T=-cN/|c|=|N|.
\]
Each reading uses only the metric, physical momentum, and branch on the
slice. `elapsed_between` proves \(T(t)-T(r)=\int_r^t|N(y)|\,dy\).
`clockValue_uniform`, `smooth` and `eikonal` check spatial uniformity,
joint smoothness and \(g^{\mu\nu}\partial_\mu T\partial_\nu T=-1\).

For a future causal tangent \(V\), `calibration` gives
\[
 (dT(V))^2+g(V,V)=q(V_{\rm space},V_{\rm space}).
\]
`longest` integrates the resulting inequality along arbitrary continuously
differentiable causal tracks in the patch with strictly positive coordinate
time velocity. Equality requires zero spatial velocity everywhere.
`maximum` proves that the difference between the two readings is attained
by a constant spatial position. The definition `durations` allows different
spatial endpoints and tracks on the periodic cover, including winding.

## Scope

These are local, homogeneous, anisotropic vacuum solutions in the
infinite torus atlas, with positive cosmological constant. The calibration
is tied to the homogeneous foliation and increasing log scale. It is
independent of which normalized gauge witness is used. The logarithmic
reading becomes singular at the isotropic threshold \(S^2=3\Lambda\).
The result supplies no general refoliation-invariant clock, global
extension, or quantum time operator. A moving observer measures a shorter
proper duration whenever its spatial velocity is nonzero somewhere.
