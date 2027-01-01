# Can imposing the translation constraint account for the apparent nonlocality?

The question arises for one metric component in the vacuum torus model. A reading at a labelled spatial point becomes independent of the label when restricted to states of zero total momentum. Two such restricted readings taken at different epochs fail to commute. This alone leaves a possible explanation. The two readings might have commuted at spacelike separation before taking the restriction. In general, commuting observables can have noncommuting compressions.

The answer depends on the cost of resolving a point. The results here concern bounded local readings on the larger space. They separate two questions.

* **Can a different local construction have the prescribed physical readings?** Under the hypotheses below, an exact match at a single event excludes every sufficiently close event at a different time. There is an explicit spacing bound.
* **Does the particular unreduced Fock construction fail a locality test on physical inputs?** Yes. A single unit state satisfying the translation constraint detects noncommutation of the full operators for two fixed, spatially separated sites throughout a punctured time interval. The intermediate state in each product is unrestricted.

See `SliceReductionPhysical.lean` for the full chain of imports. The names below are in `ADM.Slice.Reduction`. All distances refer to the chosen label torus. The time variable is the chosen logarithmic scale coordinate.

## Input from the dynamics

Fix a [window in the local chart](TorusClip.md) and the wave bounds of the [restart estimate](SliceRestart.md), a transverse frame and widths. Write \(h>0\) for the Planck parameter and \(G_r(x)\) for `NeutralPoint.evolved β ρ w h r x 0 1`. This is a bounded Heisenberg reading in the clipped model on the [translation-invariant space](SliceNeutralPoint.md).

`response` gives \(C,D>0\) such that, for every sufficiently small positive \(h\), all \(|r|,|t|\le D\) and all \(x,y\),
\[
 Ch |t-r| \le \|[G_r(x),G_t(y)]\|.
\]
In the abstract lemmas `Response G c D`, \(c\) stands for \(Ch\). The lower bound comes from restarting an impulse at \(r\). There is no assumption of a time-independent Hamiltonian.

## Compression without commutator preservation

Let \(J:E\to F\) be a complex linear isometry of complete Hilbert spaces. Let \(T_d:F\to F\) be complex linear isometries indexed by shifts. Assume their simultaneous fixed space is exactly \(JE\) (`Fixed`). Write \(P=J^*\). For the initial family \(A_x\) assume only
\[
 T_d A_x J v = A_{d+x} Jv \qquad(\text{`Moves`}).
\]
No spatial continuity, measurability or group law is needed here. The later reading \(B\) need not transform covariantly. The argument uses self-adjoint \(A_x,B\) and \(\sup_x\|A_x\|\le M\).

1. The compressed value \(P A_x J\) is independent of \(x\). On a physical input \(Jv\), the closed real convex hull of the orbit \(A_xJv\) has a unique vector of minimum norm. Applying \(T_d\) leaves it unchanged. It lies in \(JE\) and every point of this convex hull has the same projection. Thus this minimum equals \(J P A_0 Jv\) (`Fixed.hull`).
2. The skew form \(w\mapsto\langle w,BJv\rangle-\langle BJv,w\rangle\) is continuous and real-linear. An upper bound on its magnitude passes to the convex hull. Testing unit vectors recovers the norm of the skew-adjoint compressed commutator. No assertion that \(P A_x B J=P A_x J P B J\) is used.
3. First replace the initial family by [translated cubic grid averages](SliceSiteGrid.md). This keeps its compression. With
\[
 s(x,y)=\max_i|\sin((x_i-y_i)/2)|,\qquad 0<d\le k/(4\pi),
\]
suppose \(\|[A_x,B]\|\le\varepsilon\) whenever \(d<k s(x,y)\). A grid can be chosen with at most one exceptional point in every translate, of relative weight at most \((4\pi d/k)^3\). The [scan estimate](SliceSiteScan.md) controls the remaining exceptional term. Steps 1 and 2 give `Moves.cubic`,
\[
 \|[P A_0 J,P B J]\|\le\varepsilon+
   2M\|B\|(4\pi d/k)^3.
\]

The cubic power is essential. Even though translations remove the spatial label on physical inputs, three spatial directions make the exceptional part too small to support the required linear response with bounded amplitude. The argument uses small nonzero time differences at fixed \(h\).

## Exclusion and finite capacity

Use the hypotheses of the [marked deformation tests](SliceEvents.md) for a smooth compact periodic family on a common patch, at a horizontal surface \(b\). They provide \(k,M>0\), local self-adjoint readings of norm at most \(M\), and commutation whenever \(|t-r|< k s(x,y)\) in the stated neighborhood. These hypotheses incorporate the marked domain and regularity requirements. For the abstract bounds it suffices to assume `Events.Local` directly.

Suppose the compression agrees with \(G\) at one event at each of two distinct times in \([-D,D]\cap(b-k,b+k)\). The sites can differ. Covariance on physical inputs at the initial time alone gives the separation bound (`Response.gap_le`)
\[
 |t-r|\ \ge g=\min\!\left\{\frac{k}{4\pi},
  \sqrt{\frac{c}{2 M^2(4\pi/k)^3}}\right\}.
\]
If covariance holds at all matched times, there are at most \(\lfloor 2D/g\rfloor+1\) of them (`Response.capacity`, `Response.event`). For the actual vacuum family, `vacuum_obstruction` allows different comparison spaces and meters at each \(h\). The geometric constants can also vary with \(h\). This gives no uniform event count across arbitrary instruments. Without assuming commutation, `Response.outside` instead identifies an outside-cone commutator exceeding \(c |t-r|/2\) for sufficiently close calibrated epochs.

## A physical state detects the full product

Use the explicit [Fock translations](SliceSpatialAction.md). Their fixed space is exactly the constrained space, and the full readings transform covariantly. Let \(A_r(x)\) denote `evolvedFull` and \(V_r(y)=\partial_r A_r(y)\). The [site derivative](SliceSiteVelocity.md) includes the explicit scale term \(2A_r(y)\). It obeys \(\|V_r(y)\|\le N/h\) for \(0<h\le1\). [Taking the derivative of the physical response](SliceSiteResponse.md) bounds the commutator of the two compressions from below by \(Ch\).

`neutral_witness`, via `Moves.jet` and `Detected`, gives constants \(C,K,D>0\) before the small-\(h\) limit. For all sufficiently small \(h>0\), every \(|r|<D\) and every \(y\), there are a site \(z\) and a neutral unit vector \(v\) with
\[
\begin{split}
 s(z,y)^3&>K h^2,\\
 |\langle Jv,[A_r(z),V_r(y)]Jv\rangle|&>Ch/2,\\
 |\langle Jv,[A_r(z),A_t(y)]Jv\rangle|&>(Ch/2)|t-r|
 \quad(0<|t-r|\text{ sufficiently small}).
\end{split}
\]
One can take \(K=C/((8MN+C)(4\pi)^3)\) for the uniform bounds above. `Moves.scan` chooses the vector before searching for the site. The scalar derivative then gives the last line, including the case in which the equal-time value already differs from zero. The state, site and punctured neighborhood may depend on \(h,r,y\). For any finite propagation speed the fixed pair is outside the corresponding cone when \(t\) is close enough to \(r\).

This tests a particular quantization and its literal marked position labels. The theorem supplies no \(h\)-independent distance lower bound, detector protocol for measuring the full product inside the constrained space, or claim of faster-than-light signaling. Relational rods, a change of gauge, an additional transport around loops, unbounded fields and finite spatial resolution require separate tests.
