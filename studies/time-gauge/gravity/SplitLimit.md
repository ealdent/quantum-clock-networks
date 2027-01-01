# Classical convergence for periodic stencil brackets

For each fixed finite tree of Poisson brackets of local polynomial functionals,
the lattice value converges to the continuum value. The scaled derivatives in
individual lattice coordinates converge uniformly over sites to the samples
of the continuum variational derivatives. The same statement for values holds
coefficient by coefficient on any fixed finite family of external modes, after
the change to independent complex oscillator labels.

`SplitLimitAll.lean` imports the proofs in namespace `ADM.SplitLimit`.
The core theorem is `Tree.limit` in `SplitLimit.lean`. All analytic steps
below, including integration by parts, the moving finite differences and
the normalized sum limit, are checked in Lean.

## Precise class and normalization

Write \(N=n+1\), \(h=2\pi/N\), \(b=N^3\). The torus has period \(2\pi\)
in each of three directions and normalized volume one. Each site
\(s\in(\mathbb Z/N)^3\) carries finitely many canonical pairs with component
index \(a\in\kappa\). The address `(s,a,false)` denotes \(Q_s^a\) and
`(s,a,true)` denotes \(P_s^a\). The fields and external coefficients belong
to `TorusSpace.R`, the full smooth real periodic algebra. Restriction
`restrict n x` samples each field at \(hs\) with a representative for each
residue.

A density `Expr` is built by addition, subtraction and multiplication from
coefficients and fields, with two spatial operations on any subexpression.

* `Op.move u` translates by an integer vector \(k_n\) of sites.
  It requires \(hk_n\to0\). `Near.fixed` and `Near.bounded` cover
  the constant and uniformly bounded cases.
* `Op.diff i r` applies
  \[
     D_{i,n}F(s)=\frac{F(s+r_n e_i)-F(s-r_n e_i)}{2r_nh},
     \qquad r_n\in\mathbb N_{>0},\quad r_nh\to0 .
  \]
  The optional sign flag also allows its negative. `Radius.fixed` takes
  an actual positive radius.

In the continuum the move becomes the identity and the difference becomes
the corresponding signed spatial derivative. Each leaf integrates one
density, using \(b^{-1}\sum_s\) or the normalized torus integral.
A `Tree.fork` takes the Poisson bracket of the two child functionals.
The degree and depth may be arbitrarily large and are fixed before refinement.
The theorem allows all positive sizes, including a subsequence of odd sizes.
Small sizes can have colliding stencil sites. Additional site separation
assumptions for contraction counts are separate.

For example, use the radius-one and radius-two operations on the two factors
of a product of gradients, or compose two radius-one operations on one
field for a second derivative. A shift by eight sites in direction 1 is
`Near.fixed (fun i => if i = 0 then 8 else 0)` with zero-based axes.
The shift can act on a field or an entire differentiated subexpression.
External smooth lapse and shift functions, and any fixed derivatives of them,
can appear as coefficients. The class includes cofactor-expanded densities
once expressed as polynomials. Inverse fields, a growing bracket depth and
arbitrary mesh-dependent smearings fall outside this assertion.

## Why a bracket tree stays in this class

The grid bracket is defined using ordinary scalar derivatives of functions
of the site coordinates. At each fork it is
\[
 b\sum_{s,a}
 \left(\partial_{Q_s^a}F\,\partial_{P_s^a}G-
       \partial_{P_s^a}F\,\partial_{Q_s^a}G\right).
\]
The continuum bracket is the integral of the same antisymmetric expression
in smooth gradients. A gradient \(g_j\) must give the derivative along
every smooth perturbation \(\phi\) of component \(j\) by
\(\int g_j\phi\). `Tree.has_unique_gradient` proves existence and uniqueness
at every subtree. Testing with the difference of two proposed gradients
and using positivity of the mean of a nonzero square proves uniqueness.

The symbolic recursion `Expr.pull` starts with weight one. It propagates a
weight through a product by multiplying it by the opposite factor and
adding the two contributions. A spatial operation transfers its transpose
to the weight. A translation transfers by inverse translation and a
centered difference transfers with a minus sign. Both identities hold
exactly on the grid by reindexing. In the continuum they follow from the
identity operator and periodic Stokes. Only ordinary field variation
uses a product rule. No continuum Leibniz rule is assigned to a finite
difference.

`Expr.derivative` proves this recursion gives actual directional derivatives.
Along an affine perturbation each expression is a finite sum of scalar
curves times fixed algebra elements. Differentiating those scalar curves
commutes with every linear step and trace. In particular, testing the
lattice variation against a spike at one site gives
\[
 \partial_{x_s^j} F_n=b^{-1} E_{j,n}(F)(s)
\]
for the Euler expression \(E_{j,n}\), by `Expr.coord_derivative`.
The two factors \(b^{-1}\) in a bracket and the canonical \(b\) leave
precisely \(b^{-1}\) for the new sum. `Tree.grid_expansion` and
`Tree.continuum_expansion` now express the two recursively defined brackets
as the same fixed symbolic density interpreted in their respective models.
No derivative freezes a factor made from the evolving fields.

## Smooth limit and the grid mean

`Expr.sample_value` proves that evaluating on sampled fields is the same
as sampling a smooth lift. The lift translates smooth functions by the
actual physical displacement and uses the same difference quotient.
`eval_rot` checks the period at wraparound.

`Jets F f` means convergence of every ordered spatial derivative as
\(n\to\infty\) and the evaluation point tends to any chosen point.
This implies uniform convergence of each derivative by compactness of
a common period cell. Products preserve this condition by iterating the
ordinary derivative rule on the smooth lifts. For a centered difference,
commute the chosen spatial derivatives through the translations first.
The scalar mean value theorem along the coordinate line gives the value
of the next derivative at a displacement at most \(r_nh\).
The displacement can depend on both \(n\) and the evaluation point.
`Joint.move` and `Jets.center` therefore apply at every nesting depth.
No estimate divides a pre-existing convergence error by \(h\).

For a lifted density \(F_n\), average its translates by all grid nodes to
obtain \(A_n\). Its torus mean is the mean of \(F_n\), and \(A_n(0)\)
is the normalized grid sum. The function \(A_n\) is exactly invariant
under grid translations. Reduce an arbitrary point modulo that finer
period to a vector of sup norm at most \(h\). Joint convergence gives
uniformly small variation of \(F_n\) under every such displacement,
so \(A_n\) differs uniformly from \(A_n(0)\) by a quantity tending to
zero. This proves `Joint.mean_limit`.

Together these arguments give `Tree.limit_jets` even when each input field
varies with \(n\) and converges in `Jets`. For fixed fields, `Tree.limit`
is the specialization
\[
 T_n(\operatorname{restrict}_n x)\longrightarrow T(x).
\]
Applying the same smooth proof to an Euler expression yields
`Tree.coord_limit`
\[
 \max_s\left|b\,\partial_{x_s^j} T_n(\operatorname{restrict}_n x)
                 - g_j(hs)\right|\longrightarrow0.
\]
`Tree.coord_restrict` gives the exact sampled lift of the scaled derivative.
Every ordered spatial derivative of that lift also converges uniformly
by `Expr.jets` and `Jets.uniform`.

## Coefficients on external modes

Take any affine family \(x(z)=x_0+\sum_i z_i v_i\) in finitely many real
parameters with arbitrary smooth profiles \(v_i\). In particular these
can be fixed real Fourier modes. `Tree.probe_decompose` constructs a
finite set \(S\), fixed real polynomials \(w_\alpha\), and real sequences
\(a_{\alpha,n}\to a_\alpha\) such that
\[
  T_n(\operatorname{restrict}_n x(z))
     =\sum_{\alpha\in S} a_{\alpha,n}w_\alpha(z),\qquad
  T(x(z))=\sum_{\alpha\in S}a_\alpha w_\alpha(z).
\]
The decomposition follows the syntax of the expanded tree. Multiplication
takes the product of two finite index sets and every spatial operation
acts on the field coefficient. Thus one fixed polynomial span suffices
for every grid size. `Tree.probe_limit` proves convergence under any fixed
real-linear extraction into a topological real module. `Tree.complex_coeff_limit`
includes taking a specified coefficient after a fixed complex polynomial
substitution.

For each mode use independent complex labels \(a,c\) obtained on real test
values from \(a=(q+ip)/\sqrt2\), \(c=(q-ip)/\sqrt2\). The inverse is
\(q=(a+c)/\sqrt2\), \(p=-i(a-c)/\sqrt2\).
`Labels.oscillator_inverse` and `Labels.canonical_inverse` check both
compositions. `Tree.oscillator_limit` constructs lattice and continuum
polynomials in the independent variables with converging coefficients.
`Tree.label_limit` also works for polynomials supplied by another construction.
It suffices to match their values at real test coordinates, eventually for
the lattice family. Its refinement filter can select the odd sizes beyond
a fixed mode cutoff. The formal polynomial identity treats the two labels independently. `Labels.complex_ext` establishes uniqueness
from the real tests.

## Independent discretizations and rotations

A continuum equality established on a short segment in every direction
through one base field holds on the entire polynomial class of field values
for those two trees. `Tree.continuum_of_rays` uses a one-parameter probe and
polynomial uniqueness near zero. The segment length may depend on the
direction. This allows, for example, an identity proved on positive metrics
to be used once every affine ray through a chosen positive metric stays in
that domain near the origin.

Given such a functional equality, `Tree.fork_congr` substitutes it at any
finite bracket depth. `Tree.grid_gap`, `Tree.coord_gap` and
`Tree.extraction_gap` say that the independently regulated results differ
by quantities tending to zero for their values, scaled site gradients and
fixed coefficient extractions. Thus an independently discretized polynomial
right side can be compared in a further classical bracket once its continuum
identity is established. Equality only at a single field configuration
would not justify this step.

`Spatial.grid_cov` proves exact finite covariance under signed permutations
of the three spatial axes. Coefficients pull back, shift vectors transform
inversely, a reversed axis changes the sign of its derivative, and
configurations reindex together. `Spatial.continuum_cov` follows by
uniqueness of the limit. `Tree.continuum_erase` proves that deleting moves
and choosing unit radii does not affect a continuum tree.
`Spatial.rotated_gap` allows an independent choice of the admissible
displacements and radii after transforming the axes. These statements
keep the canonical component labels fixed. They concern the cubic torus
symmetries and do not assert continuous spatial rotation symmetry of a
finite grid or covariance of any extra tensor-index transformation.

## Scope and proof entry points

The finite bracket is classical throughout. The factor \(b\) is the real
canonical normalization corresponding to the stipulated site commutator
\(i b\). Any Wick contraction identity, occupation-basis matrix-element rule,
gravity-specific continuum identity, or existence of a limiting operator
needs its own argument. In particular this proof gives no control of
multiple quantum contractions at higher commutator depth.

| Lean import | Main use |
| --- | --- |
| `SplitLimitBase` | Addresses, coordinate derivative, bracket, offsets and syntax |
| `SplitLimit` | Exact symbolic expansions, smooth convergence, grid means and scaled gradients |
| `SplitLimitExtract` | Real and complex polynomial coefficients on fixed probes |
| `SplitLimitReplace` | Substitution through continuum identities and regulator changes |
| `SplitLimitSpatialTree` | Exact lattice and continuum covariance for signed permutations |
| `SplitLimitOscillator` | Matching independent complex variables by real tests |
| `SplitLimitAll` | Full interface, including the oscillator existence and rotation comparison theorems |

The proofs were checked incrementally with Lean 4.24, `--trust=0` and
warnings treated as errors. The public theorem axiom reports use only
`propext`, `Classical.choice` and `Quot.sound`.
