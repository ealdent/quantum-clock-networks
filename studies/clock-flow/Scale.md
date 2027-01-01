# The energy cost of a clock

[Study 26](README.md) · [The finite inference](Resonance.md) · [Continuum test](Refinement.md) · [Physical matrix checks](checks/scale.py)

**A fine clock need not approach ordinary time evolution.** For the circle inferred from diagonal contacts, requiring a simple ground state sharply limits the spectral gap. It also prevents the phase of a *bare additive energy* from approaching a linear function on a fixed calibrated band. The obstruction survives unequal reading probabilities and offsets that become singular as the number of positions grows. A zero mode inside the spectrum can escape it.

These statements are about a particular response law. They cannot exclude arbitrary positive Hamiltonians with a given stationary state. Squaring a constraint retains its nullspace. Squaring the *changed* constraint generates cross terms, so it no longer implements the same independent additive contacts.

## 1. Physical units and a polygon

Use the notation of [Resonance](Resonance.md), put the reference first in the inferred list and let $N\ge3$. Orient the listing so that $b>0$. Remove the bare phases by a diagonal unitary. Let $p_i>0$ sum to one, $D=\operatorname{diag}\sqrt{p_i}$, $\psi_i=\sqrt{p_i}$, $P=I-\psi\psi^\dagger$. Put $t_i=d_i/b$ **including** $t_o=h/b$. In this note $t_i$ is an offset ratio, separate from a dial strength. Let $S$ be the full skew matrix with ones above the diagonal.

The inverse on $\psi^\perp$, extended by zero on the bare state, is

$$
H^+ = b P D\,[\operatorname{diag}(t)+i S]\,D P. \tag{1}
$$

To check it, solve $Hx=f$ for $f\perp\psi$. In aligned coordinates $X=D^{-1}x$, $y=Df$ has sum zero. The nonreference differences are $X_i-X_o=(L y_{\ne o})_i$. The differences of $b[\operatorname{diag}(t)+iS]y$ give those same expressions, using $y_o=-\sum_{i\ne o}y_i$. Only a constant remains free. Left multiplication by $PD$ restores the physical basis and removes that freedom. The projections matter for nonuniform weights.

The quadratic form of (1), divided by $b$, and the physical norm of $f$ are

$$
Q_t(y)=\sum_i t_i|y_i|^2 - 4\mathcal A(y),\qquad
4\mathcal A(y)=2\sum_{i<j}\Im(\bar y_i y_j),\qquad
\|f\|^2=\sum_i |y_i|^2/p_i.
$$

The $y_i$ are edges of a closed polygon in the complex plane. The area is signed, with crossings allowed. The formula follows by summing the oriented triangles from the origin. [Energy.lean](formal/Energy.lean) proves the quadratic identity directly for the grounded inverse in the inferred order. [Calibration.lean](formal/Calibration.lean) proves the positivity equivalence all the way back to the grounded block $A$.

## 2. A one-number ground test

Let $\alpha(t)=\operatorname{arccot}t=\pi/2-\arctan t\in(0,\pi)$. Then

$$
\boxed{\quad H\text{ has a simple zero ground state}\quad\Longleftrightarrow\quad
\sum_i\alpha(t_i)<\pi .\quad} \tag{2}
$$

Two consecutive sites with offsets $s,t$ and edges $z,w$ contribute the following, in addition to their shared interaction with the remaining edges,

$$
s|z|^2+t|w|^2-2\Im(\bar z w)
=\frac{st-1}{s+t}|z+w|^2+
\frac{|(s+i)z-(t-i)w|^2}{s+t}.
$$

A strictly positive form requires $s+t>0$ by testing $(1,-1,0,\ldots)$. Exactly then the two angles sum to less than $\pi$. The first coefficient on the right is the cotangent of their sum. Every specified $z+w$ has a unique split killing the square. Combining sites and reversing the steps proves (2) by induction. Equality gives a nonnegative form with an extra zero direction. The inferred finite inverse must be nonsingular on the complement, so equality is a boundary of the model. At most one $t_i$ can be nonpositive under (2).

[Angles](formal/Turn.lean) · [Squares](formal/Polygon.lean) · [Both implications](formal/Ground.lean) · [Boundary construction](formal/Boundary.lean).

### The entire spectrum

For completeness, the $N-1$ eigenvalues of $H^+$ on $\psi^\perp$ are the unique roots $\mu_k$ of

$$
\sum_i \alpha(t_i-\mu_k/(bp_i))=k\pi,\qquad k=1,\ldots,N-1.
$$

Indeed write $s_i=t_i-\mu/(bp_i)$. The shifted form has a kernel direction when $(s_i-i)y_i-2i\sum_{j<i}y_j$ is a common constant. Here $i$ in a coefficient denotes the imaginary unit. Start with that constant nonzero. Moving past a site multiplies the running right hand side by $(s_i+i)/(s_i-i)$. It returns to the initial value precisely when the edges close. A zero constant gives only the zero vector. The angle sum increases continuously from zero to $N\pi$. This also proves simplicity. The nonzero physical energies are the reciprocals. The scalar product method has close precedents, particularly [Sierra's ordered sign kernel](https://arxiv.org/abs/math/0510572). The derivation here uses the projected inverse and includes the reference weight.

## 3. The best possible gap

There is a unique $c>0$ with
$$\sum_i\arctan(p_i/c)=\pi.$$
For the distance $\Delta$ from zero to the rest of the spectrum,

| Class at fixed $p,b$ | Bound | Sharpness |
|---|---|---|
| Simple zero, either sign of the other levels | $b\Delta\le1/c$ | $t_i=0$ attains it for odd $N$. For even $N$ take an arbitrarily small uniform shift in the physical metric. |
| Simple zero ground state | $b\Delta<1/(2c)$ | $t_i=(c+\epsilon)/p_i$, $\epsilon\downarrow0$, approaches it. |

**Proof.** Set $w_i=1/p_i$, $M=\sum w_i|y_i|^2$. By the equality case of (2) for $t=cw$, every closed polygon has $4|\mathcal A|\le c M$, with equality $4\mathcal A=cM$ on some nonzero $y$. Use $y$ and its complex conjugate. Their two values of $Q_t$ differ by $2c M$. At least one has absolute value at least $c M$. If both must be positive the larger exceeds $2c M$. Conversely the form with $t=0$ has radius exactly $c$, and adding $\epsilon w$ shifts every eigenvalue of the dimensionless inverse by $\epsilon$. At $t=0$ the spectrum formula has an extra zero exactly for even $N$. Avoid the finitely many singular shifts. [Lean](formal/Rayleigh.lean) verifies the lower bounds and the attaining or limiting forms, expressed as quadratic inequalities. The passage to spectral norms uses the Hermitian spectral theorem.

For uniform weights $c=\cot(\pi/N)/N$. A common physical energy $v$ gives the small-signal phase derivative $2b$ below. The maximum product of this derivative and the gap approaches $2\pi$ in the first class and $\pi$ in the second. The bounds concern the **bare** gap. The detuned problem can lose its zero mode altogether.

## 4. Curvature is an area

Set $x=bv$. Apply the same physical additive scalar $v$ at every site. The factor in the oriented product has numerator $1+p_i x(t_i+i)$ and denominator its conjugate. Let $\Theta(x)$ be its accumulated **half** phase, summed over the sites and continued from zero. The phase of the entire product is $\phi(v)=2\Theta(bv)$. For $x>0$,
$$
\Theta(x)=\sum_i\alpha\left(t_i+\frac1{p_i x}\right),\qquad
\phi'(0)=2b,\qquad -\frac{\phi''(0)}{\phi'(0)^2}=\sum_i p_i^2 t_i.
$$

This is a response observable or a prediction from calibrated parameters. An arbitrary common load will generally be off resonance. It is insufficient to observe only the existence of an exact zero at that load.

**Sharp curvature bound.** If $\max p_i<1/2$, form a convex cyclic polygon with consecutive edge lengths $p_i$ and area $\mathcal A_p$. Every ground clock satisfies

$$
\boxed{\qquad -\phi''(0)/\phi'(0)^2>4\mathcal A_p .\qquad}
$$

In fact *any* closed polygon of those lengths gives a lower bound by $Q_t>0$. Take consecutive half central angles $\gamma_i$ of the cyclic polygon, so $\sum\gamma_i=\pi$, $p_i=2R\sin\gamma_i$. One angle may exceed $\pi/2$. Then $\sum p_i^2\cot\gamma_i=4\mathcal A_p$ by summing the signed triangles with vertex at the center. The offsets $\cot\gamma_i+\epsilon$ give strict ground models approaching equality by (2). This proof also shows why that polygon maximizes the signed area for the given lengths. For existence, increase $u$ from zero to $1/\max p_i$ and take the small arcs $\arcsin(u p_i)$. If their sum reaches $\pi$ use that value. Otherwise the sum of the other arcs minus the largest changes from positive near zero to negative at the upper endpoint. At its zero replace the largest arc by its supplement. See also [Pinelis, existence and uniqueness of cyclic polygons](https://digitalcommons.mtu.edu/michigantech-p/4627/).

[Boundary.lean](formal/Boundary.lean) constructs a closed equality direction with squared edge lengths $r/(1+t_i^2)$ and proves the strict supporting inequality for all other ground offsets. Set $r=4R^2$. The geometric identification and existence argument are written here.

At $\max p_i=1/2$ the sharp infimum is zero by the collinear polygon. At $\max p_i=P>1/2$ the infimum is $-\infty$. In both cases let the dominant half angle be $\pi-\epsilon$ and take all other angles proportional to $p_i$, with sum $\epsilon-\epsilon^3$. The curvature equals $[(1-P)^2-P^2]/\epsilon+O(\epsilon)$. For uniform weights the bound is $\cot(\pi/N)/N$, approaching $1/\pi$.

## 5. A finite-energy obstruction, including singular limits

A bound on a derivative at zero alone could disappear on every fixed nonzero interval. The following estimate avoids that gap. Let $\delta=\max p_i\le1/6$. For **every** ground clock,

$$
\boxed{\qquad
\Theta(2)>3\pi/4\qquad\text{or}\qquad
1-\Theta(1)\ge\frac1{\pi+1}-4\delta .
\qquad} \tag{3}
$$

At $\delta\le1/64$ this forces a discrepancy exceeding $0.35$ radians in at least one full phase from the linear targets $2$ and $4$. There is no winding ambiguity in this comparison. Equation (2) gives $0<\Theta(x)<\pi$ at every positive $x$. In the first alternative the full phase exceeds $3\pi/2$ and stays below $2\pi$. In the second it is between zero and two at the first test.

**Proof.** For $z=p_i x>0$ and $t_i\ge0$, put $\alpha_i=\alpha(t_i)$. The inequalities $\alpha(t)\le1/t$ for $t>0$ and $(1+t)\alpha(t)\ge1$ for $t\ge0$ give
$$
\alpha(t_i+1/z)\le\frac{z}{1+zt_i}
\le\frac{z\alpha_i}{z+\alpha_i}+z^2
\le a^2\alpha_i+(1-a)^2 z+z^2
$$
for any real $a$. The last step is a square. A negative $t_i$ occurs at most once. If $1+p_i x t_i\ge\eta>0$ on all sites, bound its contribution by $\delta x/\eta$. Sum and take $a=x/(\pi+x)$. This gives
$$
\Theta(x)\le\frac{\pi x}{\pi+x}+\delta x^2+\frac{\delta x}{\eta}.
$$
If $\Theta(2)\le3\pi/4$, each $t_i+1/(2p_i)\ge-1$, so $1+p_it_i\ge1/2-\delta\ge1/3$. Set $x=1$ and $\eta=1/3$. [PhaseRate.lean](formal/PhaseRate.lean) · [Frequency.lean](formal/Frequency.lean).

The leading envelope is sharp. At $p_i=1/N$ and $t_i=N(c+1/N)$ the response tends to $\pi x/(\pi+x)$. In contrast, a centered odd clock gives $N\arctan(x/N)\to x$. An exceptional negative offset can fool a **single** positive-energy test even with arbitrarily small $\delta$. [The checks](checks/scale.py) tune this explicitly, recover the levels and determinant from physical matrices, and include nonuniform profiles and polygons with a major arc.

## 6. How far does this go?

The result disallows finer and finer **ground circles of this type** simulating a fixed linear phase band through energies $1/b$ and $2/b$ by just adding the bare system Hamiltonian. The same proof works at any two fixed $0<x<y<\pi$ by using $\Theta(y)\le\alpha(-M)$ with finite $M\ge0$ chosen large enough. Then $\eta=1-x/y-M\delta x$ is eventually positive. The gap between $x$ and the limiting envelope is $x^2/(\pi+x)$.

Changing the way a physical energy is coupled matters. Calibrating every term by a nonlinear function of that energy can cancel the offsets. Sending the energy band to zero also evades the obstruction. Neither experiment explains the absolute unit $b$ or why all material systems couple in the same way. [Refinement](Refinement.md) gives a positive test for a shared time coordinate and checks the raw clock readings too.
