# From spherical ADM data to the two null momentum equations

Use $G=c=\hbar=1$ and radial coordinate $r$. The spatial metric is
$\Lambda^2 dr^2+R^2 d\Omega^2$ with positive $\Lambda,R$. In the Lean
namespace `Schwarzschild`, `ADM` records values and radial derivatives at one
sphere. `Slice` uses real functions and `HasDerivAt`. The names `L,P,Q,D`
mean $\Lambda,P_\Lambda,P_R,H_r$.

The inputs are the angularly integrated vacuum ADM action and the choice of
canonical coordinates in [Kuchař, *Geometrodynamics of Schwarzschild Black
Holes*](https://arxiv.org/pdf/gr-qc/9403003) (K), and the mass-scaled null
chart in [Varadarajan, *Kruskal coordinates as canonical variables for
Schwarzschild black holes*](https://arxiv.org/pdf/gr-qc/0011071) (V).
The global canonical maps, choice of falloffs, clocks at both infinities and
remaining mass pair are taken from K (93)–(97), (138)–(151) and V (21)–(34),
sections 5–6. The proofs below check the local changes of variables and keep explicit
boundary terms.

## Curvature coordinates

`ADM.momenta` and `ADM.legendre` differentiate K (22) and recover K (23)–(24),
(32)–(33), retaining $(\Lambda P S)'$ for shift $S$. Put
$x=R'/\Lambda$, $y=P/R$, $F=x^2-y^2$ and $M=R(1-F)/2$ as in K (80)–(82).
`Slice.mass_first_integral` proves K (114) by differentiating the actual mass
function,

$$ M'=-x H-yD/\Lambda. $$

`Slice.mass_constant` gives a single mass on a vacuum slice. For $F\ne0$,
`ADM.radial_momentum` derives $F\Pi_R=yH+xD/\Lambda$ from the independent
momentum formula K (90). `ADM.curvature_iff` proves
$(H,D)=0\iff(M',\Pi_R)=0$. `ADM.lorentz_frame` and `ADM.generator` pair
$(P_T,\Pi_R)=(-M',\Pi_R)$ with the unit normal $(x/F,-y)$ and tangent
$(-\Lambda y/F,R')$ for the metric $\operatorname{diag}(-F,F^{-1})$.
`ADM.local_liouville` checks K (94) including the logarithmic flux.

At $F=0$ and $P\ne0$ the Killing-time slope cannot be finite.
`ADM.horizon_loss` exhibits regular data with $M=1/2$, $M'=0$ and zero
radial numerator but $(H,D)=(1/2,-1/2)$. Pointwise denominator clearing
loses information.

## Through the horizon

For $M>0$ set $\rho=R/(2M)$. Choose $a,b>0$ with $ab=\rho e^\rho$.
In V (69)–(77) this means $\Lambda_1=-\Lambda b/(4M)$ and
$\Lambda_2=-\Lambda a/(4M)$. The reconstruction rewrites V (84)–(87) as

$$ U=-a(x-y),\quad V=b(x+y),\qquad
 P_U=2M(H-D/\Lambda)/a,\quad P_V=2M(H+D/\Lambda)/b. $$

`Slice.a` integrates the explicitly regular logarithmic derivative `ADM.rateA`
from a finite reference sphere with arbitrary initial boost. `Slice.b` uses
the product above. `Slice.kruskal_derivatives` differentiates both coordinates
assuming a continuous rate. `Slice.scaled_time` verifies the correction in
V (29) on the overlap with the curvature chart. `ADM.kruskal_radius` and
`ADM.inside_domain` give $-UV=(\rho-1)e^\rho$ and $UV<1$ directly from V (31).

`ADM.kruskal_projections` recovers both densities off shell, V (35)–(37),

$$ D=P_U U'+P_V V',\qquad
 \Lambda H=P_V V'-P_U U'-\frac{\rho^2 e^\rho}{2M^2}P_U P_V. $$

Their sum and difference factor through $\Lambda_1,\Lambda_2$, both nonzero
by the metric identity. `ADM.kruskal_iff` proves equivalence to $P_U=P_V=0$
also at $UV=0$. `infall.crossing` checks a one-ended example on $R>0$ with
$R=e^{2r}$, $\Lambda=2R$, $P=Q=e^r$, $2M=1$. At $r=0$ it crosses $U=0$
with $U'<0<V'$ and $V>0$.

A regular Liouville identity can be checked directly. Define $z=\log(b/a)/2$
and the one-form

$$ A=(R^2/2+RM)(x\,dy-y\,dx)-2M^2dz. $$

`ADM.null_liouville` proves, with commuting mixed derivatives,

$$ P\,\delta\Lambda+Q\,\delta R-P_U\,\delta U-P_V\,\delta V
 =\delta(\Lambda P+A(\partial_r))-\partial_r A(\delta). $$

`ADM.null_variations` and `primitive_derivative` check the differentials.
`Variation.finite_boundary` integrates the remainder to $A(\delta)|_l-A(\delta)|_u$
on a finite interval with the stated regularity and integrability. The result
leaves endpoint variations explicit. It proves neither the infinite-end limits
nor a global symplectomorphism.

## Generator and state space

`generator_first_variation` allows the metric and quadratic coefficient to
vary. On shell the velocity is $((S-N/\Lambda)U',(S+N/\Lambda)V')$.
`SchwarzschildFrame.lean` differentiates this moving frame for $-\omega\,dU\,dV$.
For $\delta_X f=\{f,G_X\}$, `Frame.adm_bracket` gives the response of $X$
to $Y$ minus that of $Y$ to $X$, with output lapse and shift

$$ S_X N_Y'-S_Y N_X',\qquad
 S_X S_Y'-S_Y S_X'+(N_X N_Y'-N_Y N_X')/\Lambda^2. $$

This is the induced bracket on embedding jets, with external smearings held
fixed. It does not assert a quantum commutator or the off-shell ADM bracket.

`SchwarzschildStates.lean` uses the momentum representation motivated by K
(169)–(172), applied to the regular coordinates. A state is a complex
functional of positive mass and two whole radial functions with
$U'<0<V'$ and $UV<1$. `Quantum.Dirac` requires a real-linear first variation
along lines within this domain, annihilated after multiplication by $-i$ on
each pure null direction. `Quantum.dirac_iff_mass` proves that the solutions
are exactly the functions of mass. Its proof moves each embedding to zero
Kruskal time at fixed spatial coordinate, then to $(-r,r)$. Both segments
stay inside the domain. `Quantum.on_vacuum` pulls the result back to
equal-mass ADM solutions.

This domain imposes no asymptotic falloffs and allows all such variations.
No unitary change of representation, physical inner product, self-adjoint
extension, or ordering of the unreduced Wheeler–DeWitt operator is assumed
to follow from the classical equivalence.

## Replay

With the project's Lean 4.24.0 and compiled Mathlib on `LEAN_PATH`, from the
directory containing these files, use a fresh local output directory.

```sh
cache=$(mktemp -d)
lean --trust=0 -DwarningAsError=true -o "$cache/Schwarzschild.olean" Schwarzschild.lean
LEAN_PATH="$cache:$LEAN_PATH" lean --trust=0 -DwarningAsError=true SchwarzschildFrame.lean
LEAN_PATH="$cache:$LEAN_PATH" lean --trust=0 -DwarningAsError=true SchwarzschildStates.lean
```

The three files request 38, 7 and 7 dependency reports respectively. Both
companion modules import only `Schwarzschild` among local modules.
