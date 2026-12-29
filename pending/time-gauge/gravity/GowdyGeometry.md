# Curvature and areal time in the polarized Gowdy vacuum

The entry point is `GowdyGeometry.lean` in namespace `ADM.Gowdy`.
The principal result `exists_curved_iff` gives an exact test on one
positive-time slice for a periodic vacuum solution to be curved on
every slice.

## What is assumed

We use the polarized areal coordinate ansatz of
[C. G. Torre, *Quantum Dynamics of the Polarized Gowdy T³ Model*, §2, (2.1)](https://arxiv.org/pdf/gr-qc/0206083#page=4)
with the overall constant $\ell=1$. In the order $(t,x,y,z)$, set

\[
 g=\operatorname{diag}(-A,A,Y,Z),\qquad
 A=e^{\gamma-\phi},\quad Y=t^2e^{-\phi},\quad Z=e^\phi .
\]

The fields are real functions of $(t,x)$ on the positive-time half-plane.
The $y,z$ derivatives vanish by construction. The spatial coordinates
have period $2\pi$. We work on the cover, and `Toroidal` requires every
metric coefficient to be periodic in $x$. The time origin is excluded.
The input also fixes the coordinate formulas for the Levi-Civita
connection, curvature and the vacuum condition $\mathrm{Ric}=0$.
Here $\phi$ is a metric polarization degree of freedom. No matter clock
or scalar stress tensor enters.

## What is derived

`signature` and `inverse_identity` check the Lorentzian signs and inverse.
The orbit area per unit coordinate area is exactly $t$, and its gradient
has squared norm $-1/A<0$ by `area_eq` and `area_gradient`. The total
area of one orbit is $(2\pi)^2 t$ in these units. Thus the reading is
geometric within this chart. Using the areal chart from the outset
leaves open its construction from arbitrary initial data.

`connection_eq` checks the 64 connection entries. `torsion_free` checks
the lower-index symmetry. `ricci_trace` identifies the Ricci formula with
the trace $R_{ij}=\sum_k R^k{}_{ikj}$. For any two regular fields define

\[
 W=\phi_{tt}+\phi_t/t-\phi_{xx},\quad
 E=\tfrac{t}{2}(\phi_t^2+\phi_x^2),\quad \Pi=t\phi_t\phi_x,\quad
 B=\gamma_{tt}-\gamma_{xx}-\tfrac12(\phi_x^2-\phi_t^2).
\]

With $H=(\gamma_t-E)/(2t)$, $M=(\gamma_x-\Pi)/(2t)$ and
$D=(W-B)/2$, `Ric_eq` proves the off-shell identity

\[
 \mathrm{Ric}=
 \begin{pmatrix}
 H+D&M&0&0\\
 M&H-D&0&0\\
 0&0&-YW/(2A)&0\\
 0&0&0&ZW/(2A)
 \end{pmatrix}.
\]

At one point all four residuals $W,\gamma_t-E,\gamma_x-\Pi,B$
must vanish. On the domain $t>0$ the first three suffice. Indeed

\[
 E_t-\Pi_x=\tfrac12(\phi_x^2-\phi_t^2)+t\phi_tW,\qquad
 \Pi_t-E_x=t\phi_xW.
\]

`vacuum_iff` uses existence of first and second coordinate derivatives
and equality of mixed partials. `vacuum_iff_C2` obtains all of that
from ordinary joint $C^2$ regularity on the open half-plane.
Our $W$ is the negative of the left side of Torre (2.2), with the
same zero set. $E$ and $\Pi$ agree with (2.3).

## Reconstruction on the circle

Fix $s>0$ and a real $c$. For any $C^2$ wave, `reconstruct` uses
Torre (2.5) with spatial base point zero,

\[
 \gamma(t,x)=c+\int_s^t E(u,x)\,du+\int_0^x\Pi(s,y)\,dy .
\]

`balance` integrates the second compatibility identity on arbitrary
oriented rectangles. `path_independent` exchanges the order of the
two legs. `Potential.hasFDeriv` and `Potential.smooth` prove joint
$C^2$ regularity of the result. `reconstruction_unique` fixes the
field at all positive times once $\gamma(s,0)=c$ is fixed.

For a periodic wave the charge
$Q(t)=\int_0^{2\pi}\Pi(t,x)\,dx$ is conserved even before
constructing $\gamma$. It equals the jump of $\gamma$ over any
period. By `exists_periodic_iff` a $C^2$ field admits a periodic
vacuum reconstruction with the prescribed base value exactly when
it is periodic, $W=0$, and $Q(s)=0$. This proves the integral condition
in Torre (2.6). No Fourier expansion is needed here.

## Detecting genuine curvature

For a periodic $C^2$ vacuum, `flat_iff_special` gives the complete
coordinate classification of vanishing Riemann curvature on $t>0$,

\[
 \phi=a+b\log t,\qquad \gamma=d+b\log t,\qquad b\in\{0,2\}.
\]

The argument uses two components. If $R^2{}_{323}$ and $R^3{}_{131}$
vanish everywhere on one circle at time $s$, then
$\partial_x(\phi_x/A)=0$ on that circle. Periodicity and Rolle's
theorem imply $\phi_x=0$. The first curvature component then forces
$s\phi_t$ to be constantly $0$ or constantly $2$. To propagate these
data, `cauchy_unique` applies the wave equation to a difference of
periodic solutions and uses

\[
 \partial_t(tE)-\partial_x(t\Pi)=t\phi_x^2,\qquad
 \partial_t(-E/t)-\partial_x(-\Pi/t)=\phi_t^2/t .
\]

The two inequalities control opposite time directions. This yields
uniqueness throughout $t>0$. The converse calculates every Riemann
component for the two exceptional families. Vanishing curvature is
a local statement and permits nontrivial global identifications.

Consequently, a nonconstant $\phi$ or $\phi_t$ on even one positive
slice forces a nonzero Riemann component somewhere on **each**
positive slice (`curved_of_variation`). Homogeneity alone does not
imply flatness. `curved_example` verifies $\phi=\log t$ and
$\gamma=\tfrac12\log t$ as a vacuum with positive $R^2{}_{323}$ at
every point and a timelike area gradient.

These are classical statements for the polarized symmetry reduction.
They neither quantize the geometry nor establish clock emergence in
unrestricted gravity. Existence for arbitrary wave Cauchy data, global
coordinate coverage beyond the ansatz and the behavior at $t=0$ are
outside these proofs.

## Explicit waves and the full initial data problem

[GowdyAreal](GowdyAreal.lean) connects the mode and geometry calculations.
With \(x\) of period \(2\pi\) choose any positive integer \(k\).
A single standing wave on \(a+b\log t\), with any nonzero initial
canonical vector, gives an exact vacuum metric with timelike area
gradient and nonzero curvature somewhere on every slice. Two spatial
antinodes at a known phase recover the amplitude and its momentum.
Their locations depend on the chosen origin.

For the unnormalized cosine and sine coefficients \(m,n\), the change
in \(\gamma\) around the circle is
\(-\pi k(q_m p_n-p_m q_n)\). Thus two real time solutions with a
nonzero Wronskian cannot by themselves be the cosine and sine
amplitudes of one periodic metric. The Wronskian used to propagate
one quantum oscillator pairs two solutions in **phase space**.
The two spatial harmonics have separate copies of that phase space.
The [Cauchy calculation](GowdyCauchy.md) extends the classical result
to arbitrary compatible smoothness-class data.
