# A geometric clock for the conformal ADM drift

Import `ShapeCovariance` for the entire development in `ADM.Quantum.ShapeTime`.
It uses the smooth periodic three-torus, the real positive metric, and the
actual shift and volume-gradient operators. The construction works with
either sign of the chosen nonzero phase coefficient \(c\). In the
positive-\(\Lambda\) application substitute \(c^2=16\Lambda/3\).
The choice of branch and the use of the leading phase equation are inputs.

## Geometry and rate

Write \(v=\sqrt{\det q}\), \(\sigma=\sqrt v\). Let \(P\) be the metric
momentum density of the project's integrated gravitational Chern–Simons
functional. Define

\[
 D=P^{ij}q_{ik}q_{j\ell}P^{k\ell},\qquad
 u=D^{1/4},\qquad r=-3c/8,\qquad
 T=\frac{\log(\sigma/u)}{r}
   =-\frac{\log(D/v^2)}{4r}.
\]

Use this formula only when \(D>0\) everywhere (`Regular`).
The coefficient \(D\) is `region.read z fourth`, \(u\) is `reference z`,
and the time field is `clock (rate c) z`. These fields are local on
their chart (`clock_germ`, `reference_germ`). The normalization of \(P\)
comes directly from the checked variational formula in this project.
No external Cotton–York normalization or transformation rule is used.

The key cancellation is `conformal_self`. Let \(C\) denote the integrated
Chern label, \(V[h]=\mathrm{avg}(hv)\), and
\(S_N=\Gamma_N(C,C)=\mathrm{avg}(ND/v)\).
The polarized cyclic identity and \(\Gamma_N(C,V[h])=0\) imply
\(\Gamma_{Nh}(V[1],S_M)=\Gamma_{Mh}(V[1],S_N)\).
The homogeneous scaling identity then gives
\(\Gamma_f(V[1],S_N)=3S_{fN}/8\).
Testing with arbitrary \(N\) localizes the result. For any smooth
\(f\), a change \(\delta q=fq\) gives \(\delta D=0\).
For a shift \(X\), \(\delta_XD=X(D)+2(\mathrm{div}X)D\).
The cancellation integrates along actual positive metrics and is
independent of the scalar. In particular \(u(fq)=u(q)\) for every
positive smooth factor \(f\) (`shape_fourth`, `reference_shape`).

The chart is inhabited. Take \(q_{00}=1,\ q_{01}=q_{02}=0\) and
the transverse block
\[
 \begin{pmatrix}
 a+b\cos x^0&b\sin x^0\\ b\sin x^0&a-b\cos x^0
 \end{pmatrix},\qquad a=5/4,\ b=3/4 .
\]
`helix_regular` proves \(P^{00}=-ab^2\) everywhere by computing the
connection response to an arbitrary smooth \(00\)-variation. It also
covers all \(a,b>0\) with \(a^2-b^2=1\).

The volume-phase drift is \(2c A_N\,dV[1]\). Its actual metric velocity
is \(-cNq/2\), the scalar velocity is zero, and `drift_clock` gives
\(\delta_N T=N\). The exact integral curve is
\(q(s)=e^{-csN/2}q(0)\). `orbit_generated` checks the generating equation
on every spatial derivative of the input fields. `realize_history`
realizes arbitrary initial clock field, lapse and scalar, with
\(T(s)=T(0)+sN\) for all real \(s\). `unique_metric` proves uniqueness
of the metric from the clock within one conformal class.

## Spatial symmetry and a signed reading

`shift_clock` and `shift_reference` give the scalar and half-density Lie
derivatives. For any path obeying the coordinate equations with shift
\(X_s\) and normal lapse \(N_s\), a material curve obeys
\(\dot x=-X_s(x)\). Along this curve `MovingAt.conserved` gives
\[
 \frac{d}{ds}\left[(D/v^2)(s,x(s))e^{4r a(s)}\right]=0,
 \qquad \dot a=N_s(x(s)).
\]
`Trajectory.transport` propagates regularity and gives the exact increment
\(a(1)-a(0)\) when every final point is reached. It assumes the input
trajectory with differentiable spatial jets and the material curves.
For the subgroup \(x^0\mapsto x^0+s\,p(x^2)\) with arbitrary smooth
periodic \(p\), `shear_generated` proves all trajectory hypotheses for
the full pullback, including the Jacobian factors on both tensor indices.
`shear_clock` and `shear_mode` give finite pullback laws for every \(s\).

A fixed coordinate point does not label a spatially invariant event.
Instead normalize \(m=u/\sqrt{\mathrm{avg}(u^2)}\) and set
\[
 \bar T=\mathrm{avg}(m^2 T),\qquad
 \dot{\bar T}=\mathrm{avg}(m^2N).
\]
`Trajectory.reading_constant` proves spatial invariance along every
regular shift trajectory. `Trajectory.reading_increases` proves strict
increase for any shift and a nonnegative, nonzero lapse at every interior
parameter value. `shear_reading` is unconditional on the regular initial
chart. The mode is unchanged by every conformal change. In the actual
half-density Hilbert space, \(B_m\) is a unit vector and
\(\langle B_m,B_{mT}\rangle=\bar T\) (`probe_normalized`, `reading_overlap`).
`modulation_injective` shows that the modulated vector retains the whole
profile. This real overlap uses phase information. It does not give a
normalized Born probability for the generally unnormalized second vector.

## A local obstruction

On a constant metric times an arbitrary positive smooth factor, with
constant scalar, no germ-local scalar time can have both shift covariance
and the required normal response. At any chosen point a smooth periodic
shift agrees with the Euclidean dilation near the point, vanishes there
and has divergence three. Its metric deformation agrees in a neighborhood
with a pure scale deformation whose scale coefficient is two at the
point. This forces any scale-invariant local reference density of nonzero
weight to vanish. A scalar clock would have zero response to the shift
and nonzero response to the matching normal. See `local_reference_zero`
and `no_local_clock`. These require only the indicated directional
derivatives and locality on a chart open along field lines.
`local_form_zero` verifies the obstruction for the existing ADM expression
language. The proof leaves nonlocal clocks and extra reference matter open.

This is a geometric coordinate and spatially invariant readout for a
specified leading drift. The readout changes under the normal generator.
It therefore needs conditioning or a relational construction to define
a Dirac observable. The results neither establish a global clock on all
metrics nor select a branch, a quantum state, or a constraint solution.
No general theorem about disconnected spatial diffeomorphisms is used.
