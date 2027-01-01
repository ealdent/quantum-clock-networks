# Constructing a slice frame from the ambient geometry

Import `SliceLorentz` and open `ADM.Slice.Lorentz`. For a symmetric smooth
ambient metric \(g\) on an open event set \(O\) and a fixed vector \(T\),
`frame g O T ho hg hs` constructs an `ADM.Slice.Frame`. A smooth ambient field
is also permitted by `fromField g O T ho hg hs hT`. Only the ambient metric
and, in the second construction, the chosen field require differentiability
hypotheses.

For a jet \(z=(p,D)\) with \(p\in O\), set
\[
 q(x,y)=g_p(Dx,Dy),\quad u=q^{-1}g_p(T,D\,\cdot),\quad
 R=T-Du,\quad L^2=-g_p(R,R).
\]
The domain requires strictly positive spatial \(q\) and \(L^2>0\).
The frame uses \(q^{-1}\) to raise covectors and \(n=R/L\) for its unit
normal, with \(L>0\). The formula for the inverse is used only where
invertibility follows from the spatial positivity test.

* `SliceLorentzBasis` proves openness of the spacelike condition by compactness
  of the spatial unit sphere. It obtains smooth inversion in the finite
  dimensional space of continuous linear maps.
* `SliceLorentzProjection` establishes smoothness of the projected normal,
  openness of the entire locus, orthogonality and unit timelike norm.
* `SliceLorentzFrame` supplies the two constructors. `mem_of_timelike` uses
  \(p\in O\), spatial positivity and \(g_p(T,T)<0\). The time direction can
  also be spacelike when its tangential component is large.
* `SliceLorentzSplit` and `SliceLorentz` prove the exact orientation criterion
  and a Lorentzian splitting. For any frame at an admitted jet,
  \((r,x)\mapsto rn+Dx\) is bijective and its pullback metric is
  \(-rs+q(x,y)\). The decomposition of \(T\) is \(Ln+Du\), with
  \(g_p(n,T)=-L\).

To use an independently calculated normal \(N\), supply the event and
spatial positivity tests, \(g_p(N,N)=-1\), \(g_p(N,Dx)=0\) for every \(x\),
and \(g_p(T,N)<0\). Then `mem_of_normal` certifies membership and
`frame_normal_eq` returns the prescribed \(N\). The smooth-field versions are
`fromField_mem_of_normal` and `fromField_normal_eq`. Unfolding the frame is
unnecessary. `frame_up_eq` tests a proposed raised covector by contraction.

This result is local in the immersion jet. It does not imply that all jets
are spacelike, that the chosen patch is nonempty for arbitrary input, or
that an ambient metric solves Einstein's equations.
