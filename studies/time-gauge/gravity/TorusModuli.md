# A local vacuum constraint chart with all five torus shears

Import `TorusModuli` and use namespace `ADM.Quantum.TorusModuli`.

For any finite set `S` of the existing nonzero TT wave sites, real center
`s` and real branch parameter `c ≠ 0`, `chart_exists S s hc` supplies one
positive-radius chart. The matter field, its momentum, and its potential
vanish. The vacuum parameter in `LatticeExact.Vacuum` is Λ = 3c²/16.
The chart is local and the radius can depend on all three choices.

## Coordinates

An input is `d = (r, (a,x), (b,p))`, with log scale `r`, five homogeneous
positions `a`, their five conjugate momenta `b`, and the original wave
positions and momenta `x,p`. Each wave site retains both real quadratures.
The open box `Inside s u.t d` requires |exp(−r) − exp(−s)| < u.t and every
individual position and momentum entry to have absolute value below u.t.
`u.near` covers a neighborhood of (s,0,0).

The first two basis matrices are diag(1,−1,0)/√2 and diag(1,1,−2)/√6.
The last three are (Eᵢⱼ + Eⱼᵢ)/√2 for ij = 01, 02, 12 in that order.
`matrix_pair` and `matrix_complete` prove orthonormality and unique expansion
for the full contraction of real matrices. The six independent symmetric
entries split into five trace-free components and one separate scale.
For a constant shear probe θ, `uniform_project` proves
`uniform (project θ) = θ`. This applies in particular to every nonzero
lattice direction via `LatticeShear.shear_probe` from `LatticeShearDirection`.

Write F(a,x) = uniform(a) + LatticeChart.field(x). On the open box,

- `u.q d` = exp(2r) (δ + F(a,x)).
- `u.P d` = exp(−2r) F(b,p) + `u.Z d`, the volume-shifted momentum.
- `(u.W d).P` = c (volumeCovector (`u.z d`) 1).1 + `u.P d`, the ADM momentum.

The correction lies in the original TT complement. In particular,
`u.project_P d` gives `project (u.P d) = exp(−2r) • b` and `u.probe_P`
gives the contraction with an arbitrary constant shear test. The independent
decoder `decode S c` recovers the entire input from the configuration and
ADM momentum, as proved by `u.decode_data` and `u.injective`.

## What the equations establish

The joint sine parametrization adds five channels to each of the two TT
fields. `angular_shape` permits the existing `LatticeChart.joint_box`
construction, so the solution uses a single joint Fourier record for the
scale, homogeneous data and waves. `u.analytic_at` proves real analyticity
of H on the box. `u.analytic_Z`, `u.analytic_q`, `u.analytic_P` and
`u.analytic_W` prove joint real analyticity of the evaluated components in
the input and spatial point. The last result includes the restored momentum.

The scalar constraint holds throughout the box. The centered vector
constraint leaves a spatially constant flux. Constant metric components
differentiate to zero and constant momenta integrate against total
derivatives to zero. Thus `u.flux` gives exactly the original translation
charges. For interior data `hd`,

```lean
u.vacuum_iff hd :
  LatticeExact.Vacuum c (u.z d) (u.W d) ↔ moment d = 0
```

Here `moment d` is `LatticeChart.moment (waves S d)`, with
`waves S d = (r,x,p)`. There are no further charge conditions on a or b.

Let ⟨p,x⟩ denote the existing sum over sites and quadratures. The reduced
Hamiltonian and the true ADM one-form satisfy

    H(d) = (c/2) [b·a + ⟨p,x⟩ + exp(2r) avg(diag Z(d))]
    Θ(d;v) = c dVol(z(d);Dq(d)v) + b·v_a + ⟨p,v_x⟩ − (v_r / hubble(c)) H(d)

Here `HJ.Flow.hubble c = −c/4`. The volume derivative is the existing
`LatticeReduced.dVol` on the actual metric tangent. `u.metric_derivative`
identifies this tangent on any differentiable input path. `u.canonical`
proves the formula with both sums written out, and `u.coefficient` fixes
the sign by the shifted momentum conjugate to log scale.

## Comparison with the original chart

`embed` sends (r,x,p) to (r,(0,x),(0,p)). On the common domain of a
moduli chart u and an original chart v for the same S and c, `u.Z_embed`
uses `LatticeChart.Window.compare` to identify their entire corrections.
`u.H_embed`, `u.P_embed`, `u.z_embed`, `u.q_embed`, `u.W_embed` and
`u.liouville_embed` identify the corresponding quantities, with tangent
directions embedded for the one-form. Centers, radii and chosen records
may differ. `u.H_germ` and `u.Z_germ` compare charts with the same center.
`u.fderiv_embed` identifies the differential along the embedded directions.

This is a local solution of the initial-data constraints with a canonical
pullback. Equality on the wave slice imposes no vanishing condition on
derivatives normal to that slice. These results establish neither dynamical
invariance under the full Einstein equations nor closure of a finite mode
set under evolution.
