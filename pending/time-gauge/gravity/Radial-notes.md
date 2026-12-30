# A local scalar clock in spherical gravity

On a regular spherical initial slice, the scalar field can serve as time and the areal radius as position. The mass is \(r/4\) and its rate per unit scalar reading at fixed radius is \(-r/2\). This rate is independent of how the lapse and shift are extended away from the observation point. This is a **classical, first-order result**. We do not yet have a quantum state or a finite interval of scalar-time evolution for this solution.

The calculation requires both gravitational constraints. A restricted family excludes periodic curvature modifications once a dynamical scalar is included. A larger family works with a sign caveat in one preprint equation. The test below differentiates the original smeared integrals on smooth fields satisfying both constraints.

## Conventions

Use \(G=1\), \(E^r=r^2\), \(r>0\), \(b=E^\varphi>0\), \(p=-2r K_r=-r K_x\), \(k=K_\varphi\), and \(\pi=P_\phi\). The canonical pairs are \((r,p),(k,b),(\phi,\pi)\), in that order. Compare [Alonso-Bardaji and Brizuela, Eqs. (2)–(6)](https://arxiv.org/pdf/2106.07595v2#page=3). The undeformed inverse radial metric is \(q^{xx}=r^2/b^2\). A dot means \(b^{-1}d/dx\), a **spatial** derivative. Write \(ds=b\,dx\) and

\[
 P=p/b,\quad T=\pi/b,\quad u=\dot r,\quad v=\dot k,\quad w=\dot\phi,\quad
 S=bU,\quad D_0=Pu+v+Tw .
\]

Then \(D[U]=\int S D_0\,ds\) and \(H[N]=\int N H\,ds\). Variations keep the original shift \(U\) and lapse \(N\) fixed. The measure and the normalized derivatives vary with \(b\).

[Radial.lean](Radial.lean) proves first-variation identities with explicit currents and all three local brackets. A jet lists the values and spatial derivatives needed at one point. The generic identities use these lists with the product and chain rules written out. For \(W=N\dot M-M\dot N\) the desired normal bracket per \(ds\), after restoring its boundary derivative, is \(W\beta r^2D_0\). In the original coordinate this generates the shift \(\beta q^{xx}(NM'-MN')\). Integration requires compatible profiles and control of endpoint terms.

## Why a scalar restricts the curvature terms

First fix the gravitational spatial derivatives to their Einstein form and allow \(g,a,A,Z,B\) to depend on \(r,k,\phi\). Take

\[
 H=Pg+a+\tfrac12(AT^2+2ZTw+Bw^2)+\tfrac12ru^2+r\,\dot{(ru)} .
\]

Removing \(\dot{(Nr^2u)}\) gives the smeared first-order density. The bracket current is \(r^2gW\). For \(A\ne0\), [`closure_iff`](RadialClosure.lean) proves that the common shift holds at all jets exactly when

\[
 \beta=g_k,\quad rg+r^2(g_r+a_k)=0,\quad
 g_\phi=Z=0,\quad AB=\beta r^2,\quad A_k=Z_k=B_k=0 .
\]

The test `weak_iff` only asks for zero after the same current correction on jets satisfying \(D_0=H=0\). It implies the entire local identity at \(\beta=g_k\). One can solve the constraints by changing only \(v,\dot u\), leaving the discrepancy at this value of \(\beta\) unchanged. This pointwise result does not require every jet to extend to a global solution.

With actual differentiability along each \(k\)-line, [`affine`](RadialRigidity.lean) forces \(g\) to be affine in \(k\). For \(a=-(1+f(k))/(2r)+rV(\phi)\), \(g=g(k)\), \(A=1/r,\ B=r^3,\ Z=0\), testing \(T=w=0\) gives \(f'=2g,\ \beta=g'\). General scalar data also force \(\beta=1\). With \(f(0)=g(0)=0\), `rigidity` gives \(f=k^2,\ g=k\) on the real line. Compare [Bojowald, Brahma and Reyes, Eqs. (14), (17)–(18)](https://arxiv.org/pdf/1507.00329#page=9) and the [matter restrictions of Alonso-Bardaji and Brizuela](https://arxiv.org/abs/2010.14437). The restriction on gravitational derivatives matters.

## Changing the spatial derivatives

[RadialGradient.lean](RadialGradient.lean) allows \(H=h+\dot{(\ell u)}\), with \(h=h(r,k,\phi,P,T,u,v,w)\) and \(\ell=\ell(r,k)\). If \(h_v=-\ell_k u\), its bracket plus \(\dot{(\ell h_P W)}\) equals

\[
 W\left[(\ell_r u+h_u)h_P+\ell\left(\dot h_P+(h_k-\dot h_v)u\right)+h_w h_T\right].
\]

For constant \(\lambda\ne0\), put \(t=\lambda^2,\ f=\sin(\lambda k)/\lambda,\ d=\cos(\lambda k),\ F=f^2,\ c=d^2,\ g=fd,\ L=1+t r^2u^2\). Use \(\ell=cr^2\) and vary only \(\sigma\) in the last term of [Eq. (36) in arXiv:2106.07595v2](https://arxiv.org/pdf/2106.07595v2#page=9),

\[
 H_\sigma=-\frac{1+F}{2r}+rV+PgL+
 c\left(\frac{3ru^2}{2}+r^2\dot u+\frac{T^2}{2r}+\frac{r^3w^2}{2}\right)
 +\sigma t g r^2uTw .
\]

[`positive_coefficient` and `sign_iff`](RadialPolymer.lean) prove that \(\sigma=+1\) gives Eqs. (37)–(38) with \(\beta=cL\) and is unique when \(tg\ne0\). At \(u=0\) the excess coefficient of \(W\) is \((\sigma-1)t g^2 r^2Tw\). The mixed term vanishes there but its variation survives. [RadialCalculus.lean](RadialCalculus.lean) checks derivatives along real curves and proves the integrated plus-sign identity given compatible differentiable profiles and integrable densities, keeping the bracket current at both ends.

The specified preprint displays \(\sigma=-1\) in Eq. (36). Independently, `recombination` substitutes [Eq. (42)](https://arxiv.org/pdf/2106.07595v2#page=10) into the classical density, multiplies by \(d\), then adds the shift from [Eq. (44)](https://arxiv.org/pdf/2106.07595v2#page=11). The shift cancels a \(v\) term and generates **the plus sign**. This identifies a discrepancy between formulas under the stated conventions. The conclusion is specific to that display. Mapping \(b\) to \(b/d\) requires \(d\ne0\), even though the resulting density extends algebraically to \(d=0\).

## A sign test on a finite interval

Set \(r=b=\lambda=1,\ p=0,\ k=\phi=x,\ \pi=-1,\ V(\phi)=(3\sin^2\phi-1)/2\) on \([a,b_*]=[\pi/4,\pi/3]\). Both constraints vanish identically for either sign. Use \(N=((x-a)(b_*-x))^2,\ M=xN\). Both lapses and their first derivatives vanish at the endpoints. [RadialWitness.lean](RadialWitness.lean) proves

\[
 \{H_\sigma[N],H_\sigma[M]\}=(1-\sigma)\int_a^{b_*} N^2 \sin^2 x\cos^2 x\,dx .
\]

The integral is strictly positive. The current that disappears on integration is \(cgN^2\). [RadialVariation.lean](RadialVariation.lean) differentiates the original second-order density per \(dx\) before integrating by parts and verifies the canonical derivatives independently. [RadialFunctional.lean](RadialFunctional.lean) justifies differentiation under the integral by a uniform local bound and dominated convergence for compatible variations with continuously differentiable jet entries. The theorem `actual_sign_test` computes the derivative of the raw \(H_\sigma[N]\) along the Hamiltonian tangent of \(H_\sigma[M]\). It is strictly positive for the minus sign and zero for the plus sign. No evolution equation or assumption that a chosen jet extends to a solution is needed for this test.

## A mass reading with a timelike scalar

For \(H_+\), [RadialClock.lean](RadialClock.lean) derives the determinant \(gw-cuT/r\) of the map from lapse and scaled shift to the rates of \(r,\phi\). Precisely when it is nonzero, arbitrary local changes of both labels are possible. This condition alone does not imply that the scalar is timelike.

Use the mass in [Eqs. (39)–(40)](https://arxiv.org/pdf/2106.07595v2#page=10), \(m=r(1+F-cr^2u^2)/2\). [RadialMass.lean](RadialMass.lean) derives its spatial and normal variations, including the constraint terms. On the constraint surface any infinitesimal lapse and shift give

\[
 \delta m=\left(r^2V+\frac{c}{2}(T^2-r^4w^2)\right)\delta r
           +r(cr^3uw-gT)\,\delta\phi .
\]

On the regular branch \(d>0\), use the Einstein metric of the transformed data. The Einstein lapse is \(dN\), the scaled shift \(S+tg r^2u N\), and the inverse radial metric \(cr^2/b^2\). [RadialRegular.lean](RadialRegular.lean) verifies the recombined rates and exhibits actual initial data

\[
 r=x>0,\quad b=x/\sqrt2,\quad \phi=0,\quad \pi=b,\quad
 p=0,\quad k=\pi/4,\quad \lambda=1,\quad V=0 .
\]

Here \(s=x^2/(2\sqrt2)\) realizes the spatial derivatives. Both constraints vanish, \(\beta=3/2\), \(m=r/4\), and the squared norms of the radius and field gradients are \(1/2\) and \(-1/(2r^2)\), respectively. The determinant is nonzero. The theorem `reading` proves existence of a motion with \(\delta r=0,\ \delta\phi=1\) and the same \(\delta m=-r/2\) for every such motion. The derivative is along the constraint generators at this slice. It does not assert a global clock or that the chosen transformed Einstein metric is the only spacetime interpretation of the modified algebra.

## What happens at zero deformation?

At \(\beta=0\) both \(r,\phi\) stop responding to the lapse. On the special patch \(r=1,\ k=\pi/2,\ \lambda=1,\ V\equiv1,\ \pi=0,\ w\ne0\), the pair \(P,\phi\) still fixes the two infinitesimal gauge motions. At zero shift the finite-range label \(\tau=-\arctan(P/\sqrt2)/\sqrt2\) advances at rate \(N\).

[RadialRelational.lean](RadialRelational.lean) proves that \(A=(P^2+2)/w^2\) is invariant to first order at fixed spatial label \(\phi\) and that \((b/\phi')^2=(A/2)\cos^2(\sqrt2\,\tau)\). It also gives an exact unit-lapse gauge orbit. This is a statement about labels on a degenerate patch. The transformed metric is unavailable there. Holding \(r,k,\pi\) fixed makes the canonical symplectic form vanish on variations tangent to this patch, so these amplitudes alone do not supply a quantum phase space. The regular mass example avoids this degeneracy.

See the [independent massless calculation](Radial-sign.md) for the arbitrary-field identity and a second example that satisfies both constraints.
