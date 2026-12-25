# Does strain coupling invalidate a finite gravity budget?

**It invalidates a bound on every material reading. A sharper bound survives for every report that resolves a fixed fraction of the allowed mass scale.** This note gives an explicit separation on the [self-gravitating ring](../../jt-memory/shell/README.md).

1. The observer can have unboundedly many alternating distinguishable sections even with finite internal dimension, positive energy and subluminal pressure in the sense $|p|\le\rho$. A static, local dependence on the sheet's expansion suffices. One can cycle a report from exactly no information about a stored sign to over 58.999% discrimination at arbitrarily large radii.
2. For **any** such derivative connection satisfying the operator pressure inequality below, the total variation of an energy report weighted by its *scaled* spectral separation is finite. The bound is independent of how fast the connection rotates. A new consequence is that fixed-contrast cycles require summably small minimum scaled gaps.
3. The counterexample spends exactly this resource. The physical gap decays as $1/r^2$ and the scaled gap as $1/r$. It does not provide an unbounded number of distinct permanent records or an unbounded number of reliable measurements of vanishing gaps. The marker-controlled version uses a direct matter interaction. The purely local version just revisits an old correlation.

This is an extension of the assumed matter physics. No claim is made that ordinary JT matter exhibits it or that the low-density limit of the model is microscopically reliable.

## 1. A local derivative term and its force

Use $r$ for the positive dilaton, $\kappa=4G_3$, $\epsilon=\kappa\hbar$ and $m=0.016$, $b=0.16$ for the two fixed mass parameters. Let $s$ denote internal canonical data with one-form $\Theta$. Replace the previous sheet action by
$$
I_{\rm sheet}=\int\left[\Theta(s)-\frac{N j(r,s)}{\kappa r}\,d\lambda
          +\hbar G(r,s)\,\frac{dr}{r}\right].
$$
Here $N\,d\lambda$ is the worldline element, with arbitrary parameter. $G$ will be a **constant** internal operator in the material frame. No periodic function of a clock, number of cycles, or waiting interval appears in the action.

The last term can be obtained as a scalar response to physical expansion. Introduce the conserved material current on the circular worldsheet $J^a=\varepsilon^{ab}\partial_b\chi$ for a comoving label $\chi$ of unit winding. Use $J^a=n u^a$ with $u^a$ a unit tangent. In the homogeneous sector with $\chi=\varphi$ the induced line element is $-N^2d\lambda^2+r^2d\varphi^2$, $n=1/r$ and $\vartheta=\nabla_a u^a=r'/(Nr)$. Then
$$
\frac{\hbar}{2\pi}\int d^2x\sqrt{-h}\,n\,\vartheta\,G
=\hbar\int G\,dr/r .
$$
This normalization is per ring. The winding labels material, with no initialized time value. Homogeneous variations of the tangential velocity about zero have no linear effect on the density. The first-order tangential change in expansion is a spatial divergence for homogeneous $G$. There is no angular flux in this reduction. This is a model of the homogeneous modes only. For the conserved-current construction and the importance of removable first-derivative terms see [Dubovsky et al., Eqs. (33) and (58)–(60)](https://arxiv.org/pdf/1107.0731). The noncommuting internal operator here is additional to the fluid in that paper.

The new one-form is independent of $N$. Hence the lapse equation and the relation between surface energy and radial velocity are unchanged at each instantaneous $j$. The momentum conjugate to radius gains $\hbar G/r$. The radius variation also gains $-\hbar G_s\,ds/(r\,d\lambda)$, the derivative **through the internal variables only**. Using the internal equations with proper element $N\,d\lambda$ gives the dimensionless pressure
$$
p_*=j-r\partial_rj+\hbar\{j,G\}.
$$
Equivalently the extra term follows by differentiating the unsquared energy jump along the coupled solution. In the reduced quantization use $p_*=j-r\partial_r j-i[j,G]$. The physical energy density and pressure are $j/(2\pi\kappa r^2)$ and $p_* /(2\pi\kappa r^2)$. This includes the reaction of the coupling. The operator inequality $-j\le p_*\le j$ is our explicit form of a dominant-energy restriction for every state of the retained sector. It is stronger than imposing it in a selected mean state.

As in the previous ring, solve the radial constraint before quantizing. On an ordinary exterior branch the unitary identification satisfies
$$
\partial_r U=i\left[F(r,j)+G/r\right]U .
$$
Here $F$ is the old radial momentum divided by $\hbar$, up to a common scalar. All we use is $[F,j]=0$ and
$$
|\partial_j F|=\frac{1}{\epsilon r^2\sqrt{W(j,1/r)}},\qquad
W(j,u)=\frac{0.144^2}{4j^2}-1+0.088u^2+j^2u^4/4.
$$
The derivative is with respect to a scalar eigenvalue. This is a choice of first-order quantization for the enlarged matter theory. It is not derived from a microscopic theory of quantum materials.

## 2. A frame-independent variation theorem

Assume finite dimension $d$, differentiability on a monotone regular exterior branch, self-adjoint generators, $p_*\le j$ in operator order, and $0\le j\le j_{\max} I$. An ordinary macroscopic exterior end supplies a finite $j_{\max}$ by the mass junction. For example $j_{\max}=0.08$ for $r\ge43$ in these units by [the mass ceiling](../../jt-classical/contact/Access.lean).

Pull back the scaled mass to the space of solutions, $J=U^\dagger j U$. Then
$$
\boxed{D=J'=\frac{1}{r}U^\dagger (j-p_*) U\ge0.}
$$
The commutator from $F$ cancels. The connection term becomes exactly the force correction in $p_*$. In particular
$$
\int_a^b\|D\|\,dr\le\operatorname{Tr}[J(b)-J(a)]\le d j_{\max}-\operatorname{Tr}J(a).
$$

Take a differentiable spectral projector $P$ for any cluster of $J$ with gap $g(r)>0$ to its complement. At a single section diagonalize $J$. Differentiation of $P^2=P$ forces $P'$ to be off-diagonal across the split. Write $B$ for its cross block, so $\|P'\|=\|B\|$. From $JP=PJ$ and the two-by-two minors of $D\ge0$ we have
$$
g^2 |B_{ij}|^2\le |D_{ij}|^2\le D_{ii}D_{jj}\qquad(i\in P,\ j\notin P).
$$
Summing and taking square roots gives
$$
\boxed{g(r)\,\|P'(r)\|
 \le \sqrt{\operatorname{Tr}(P D)\operatorname{Tr}((1-P)D)}
 \le \tfrac12\operatorname{Tr}D.}
$$
The coefficient $1/2$ is sharp locally. In dimension two choose a strictly interior, nondegenerate $J$ and $D$ with all four entries the same small positive number in the instantaneous eigenbasis. This rank-one tangent saturates both inequalities. It is realizable on a short segment by an affine mass matrix, taking the slope small enough that $rD\le2J$.

For an arbitrary old state $\rho$ and a report probability $p=\operatorname{Tr}(\rho P)$, any disjoint sections $[a_k,b_k]$ with absolute changes at least $e>0$ satisfy
$$
e \sum_k \inf_{[a_k,b_k]}g
\le \tfrac12[d j_{\max}-\operatorname{Tr}J(a_1)] .
$$
This follows by integration and telescoping. A uniform scaled gap therefore rules out infinitely many fixed-contrast changes. For a binary hypothesis test the same variation bound applies to the change of the equal-prior score by averaging the two individual probability bounds. If some fixed coarse separation is required, the number of usable crossings is finite. For decreasing gaps the theorem constrains their sum. The relevant $g$ is $\kappa r$ times the actual material energy gap.

The hypotheses matter. A freely rotating report inside an exactly degenerate eigenspace is not an isolated spectral cluster. Nor is an externally changed choice of which eigenvalues count as yes. No claim is made for arbitrary position reports or an unbounded supply of new dimensions. [Gap.lean](Gap.lean) checks the commutator and projection identities, cross-block sum, integrated scalar estimate, telescoping and saturation reductions.

## 3. Sharp escape by a shrinking spectral gap

Take a two-level material display $M$ with Pauli matrices $X,Y,Z$. At and beyond $R=100$ set
$$
h=\log(r/R),\quad \delta=10^{-8}R/r,\quad
j=0.02 I+\delta(Z_M-3I),\quad G=C Y_M/2,\quad \epsilon=10^{-6}.
$$
$C$ is a commuting sign on other internal degrees of freedom or the identity. The common part of $j$ is a physical prestress. Both $h$ and $R$ simply label sections in the derivation. The law $\delta=10^{-6}/r$ has no trigger at $R$ and $G$ has no radial profile. The static marker and label sectors here have degenerate rest cost apart from their coupling. This matter content differs from the last ring. The prior logical states can be encoded directly.

The full pressure is
$$
p_*=0.02 I+\delta(2 Z_M-6I-C X_M).
$$
Thus $0<p_*<j$, $0.019<j\le0.02$, and $W\ge1$ in every channel. The physical gap $2\delta/(\kappa r)$ is positive at each finite radius, but closes as $1/r^2$. Proper length on this end is unbounded by the same elementary velocity bounds as [Exterior.lean](../../jt-classical/contact/Exterior.lean), since the instantaneous $j$ stays in their range. The integrated strain is also unbounded. Its sign depends on the comparison direction.

For $C=+1$, omit a scalar phase. In strain coordinates the radial generator is $(Y+b(h) Z)/2$, where
$$
|b(h)|=r|F(r,j_+)-F(r,j_-)|\le
\frac{2\delta}{\epsilon r}=0.0002\,e^{-2h}.
$$
Here $j_\pm$ are the two instantaneous eigenvalues. The first term persists as the mass signal decays. This is precisely the term missing from a mass-only bound.

Write $U_+ X U_+^\dagger=xX+yY+zZ$, so $x(0)=1$, $y(0)=z(0)=0$ are the identity **operator transport** at the reference section. These are not prepared values of the memory. The equations on the unit Bloch sphere give
$$
x'=-z+b y,\qquad z'=x .
$$
Consequently $x\cos h+z\sin h-0.0001e^{-2h}$ is nondecreasing. Every positive sine peak has $z\ge0.9999$ and every negative peak has $z\le-0.9999$. Continuity gives an exact zero between each adjacent opposite pair, arbitrarily far out. The geometric ratio between positive peak radii is $e^{2\pi}$. This is an inequality on a single radial solution. No device chooses those radii to operate a switch. The opposite $C$ sector has $U_-=Z U_+ Z$ and transports $X$ to $xX+yY-zZ$.

[Strain.lean](Strain.lean) verifies the pressure and parameter bounds, differential envelope, and an infinite family of exact zero/peak pairs, conditional on the displayed scalar differential identities. [check.py](check.py) tests the transfer identities with rational noncommuting unitary products and bounds with exact fractions.

### Three different claims about those cycles

**A local phase reference and repeated ticks.** With $C=I$ and a stationary reference bit $B$, use $(I+0.6 Z_B X_M)/4$. Both local marginals are fully mixed and the old agreement is 80%. The joint report $Z_B Z_M$ has mean $0.6z$, so it changes by at least $1.19988$ between opposite peaks. This is an example of cycling a preexisting correlation by a local term. It neither creates new data nor labels which repetition one occupies. The reference defines which angular relation is being asked. The bare equal-energy reference alone has no distinguished physical axis unless one is specified.

**A direct interaction with the marker.** Take $C=Z_A$ and
$$
\rho=(I+c Z_A X_M)(I+t X_A Z_M)/4,\quad
\sigma=(\rho+X_A\rho X_A)/2,\quad c=t=0.6 .
$$
This is the [old parity source](../../jt-memory/record/README.md) with the two memory basis names exchanged. Both local states are maximally mixed and the joint eigenvalues $(1\pm c)(1\pm t)/4$ are positive. The diagonal $A$ blocks select $C=\pm1$ with opposite $X_M$ biases under $\rho$ and zero biases under $\sigma$. The resulting memory states are exactly
$$
\rho_M=(I+c z Z_M)/2,\qquad \sigma_M=I/2 .
$$
At the zero sections no test on $M$ distinguishes them. At each positive peak the same fixed population sign scores $1/2+c z/4>64.998\%$. This uses the marker-dependent constitutive coupling **directly**. It is not a way to bypass a gravity-only bound with marker-independent operations. The two candidates remain an unread projection versus a coherent state, not a test that identifies fundamental collapse.

**Reading an already stable bit.** Let a conserved sign $Z_A$ have candidate means $\lambda=0.6,0$. Use the independent old reader state $(I+cZ_B X_M)/4$ and set $C=Z_A Z_B$. The answer sign of $A$ commutes with every term. Averaging over $A$ and resolving the label $Z_B=b_0$ gives
$$
\rho_{M|b_0}=\tfrac12[I+c b_0(xX_M+yY_M)+c\lambda z Z_M].
$$
Thus the *entire* reader $MB$ has identical statistics at every zero. At each positive peak $M$ alone is exactly diagonal and scores $1/2+0.6c z/4>58.999\%$ for the two stored hypotheses. This answers the equal-reader-marginal test at arbitrarily late sections. It uses the **same** old correlations. Equality of the reader states at a zero does not assert joint independence from $A$ there. Nor does it supply a sequence of costless interventions. Performing an actual read can change subsequent statistics. There is no infinite set of independently initialized readers or permanent copies.

## 4. Is this just a basis change?

On a one-dimensional radius branch the connection is flat. Put $V=\exp(iG\log(r/R))$. In the parallel frame $\psi\mapsto V^\dagger\psi$ removes the connection from the derivative, and the mass changes to $V^\dagger j V$. The physical population projector changes to $V^\dagger P_Z V$ as well. Its measured probability is unchanged. This identifies the true resource as a **rotating, shrinking mass anisotropy** in a parallel frame. It is not a topological holonomy or a signal produced by changing coordinates alone.

If $G$ commutes with the physical report and all charges, and no independent phase reference is supplied, a transported phase cannot count as evidence here. A term with scalar constant $G$ is a boundary differential. In the example $[G,j]\ne0$ at every finite radius. The observed sign is a nondegenerate energy direction on $M$, with other signs treated as degeneracies. The spin-dependent stress correction is essential. Dropping it or holding the components of the projector fixed through the frame change gives a different experiment. Energy superselection on the *source* that forbids the old transverse correlation would likewise exclude the example.

The scale-free expansion response and coherent spin frame extending to arbitrarily small density are explicit assumptions. In that sense the new matter carries its own strain-sensitive oscillator. There is no imposed time dependence, clock origin or temperature bath. This is a logical counterexample to extending a mass-only bound by covariance and pressure alone. It is not a derivation of the oscillator from minimal gravity. Resolving the shrinking energy gap with an actual finite detector remains an additional problem. With a uniform scaled-resolution floor the variation theorem applies and the infinite alternations disappear from the accessible class.

### Finite resolution without tracking individual levels

One can avoid a hard gap completely if a material meter implements a fixed response $0\le f\le1$ with finite Lipschitz constant $L$ on **scaled** energy. In the same finite dimension, let $J_a,J_b$ be the pulled-back masses. Comparing their two eigenbases entry by entry gives
$$
\|f(J_b)-f(J_a)\|\le\|f(J_b)-f(J_a)\|_{\rm HS}
\le L\|J_b-J_a\|_{\rm HS}
\le L\,\operatorname{Tr}(J_b-J_a).
$$
The middle inequality follows since each matrix entry in the two bases is the corresponding divided difference times the entry of $J_b-J_a$, with zero on both sides for equal eigenvalues. The last inequality uses positivity of the difference. Summing over disjoint sections bounds all fixed-contrast changes without nondegeneracy assumptions. A detector with fixed spectral response to **actual** rest energy $J/(\kappa r)$ also has finite total variation on $[R,\infty)$, at most $2 L d j_{\max}/(\kappa R)$ by the product rule, monotonicity of $J$, and integration of $r^{-2}$. Its deviation from the constant response $f(0)$ is pointwise at most $L j_{\max}/(\kappa r)$. This argument assumes the response law is fixed, with no separately available rotating marker or material axis. It is a written corollary of the operator monotonicity result.
