# When selecting a location looks like writing a memory

**There is an exact obstruction in a fixed, simply connected region with minimal coupling.** Allow the observer to have its own interactions, nonzero mass, pressure, old records and gravitational stress. The local equations of Jackiw–Teitelboim (JT) gravity permit the *same entire material solution* in the presence of different independent marker stresses. A readout defined by the value of the dilaton can still distinguish those alternatives perfectly. The example below does this even with the same gravitational field and its derivatives everywhere outside the marker span, including all four corners.

This is a control for the proposed detector. It identifies the additional physics needed to record a gravity-dependent selection. The reconstruction and example are classical. The quantum obstruction below is conditional on a specified independent observer algebra. A moving boundary, global restrictions on the solution, or matter that depends explicitly on the dilaton can evade the hypotheses.

## 1. Include the observer's backreaction

Use the bulk conventions of [Chandrasekaran, §2.1, equations (2.1)–(2.5)](https://arxiv.org/pdf/2611.34924#page=7), with an additional independent observer action $I_{\mathrm O}[g,\psi]$. In second-order form the bulk action is

$$
\frac12\int\sqrt{-g}\,\Phi(R+2/\ell^2)+I_{\mathrm A}[g,\varphi]+I_{\mathrm O}[g,\psi].
$$

Neither matter sector contains $\Phi$, and they have no direct interaction. The observer can have arbitrary internal interactions, subject to covariant conservation of its stress on solutions. Matter measuring curvature or its derivatives on a fixed patch gains no information from those scalars since the curvature is constant. We fix the metric region and its reference data up to diffeomorphisms. Boundary conditions must not convey the signal. These are substantive restrictions.

Use null coordinates on a rectangle with $D=1+xy>0$,

$$
ds^2=-4\ell^2\,dx\,dy/D^2,\qquad N=D\Phi .
$$

This solves the equation from varying $\Phi$. Write the **total** stress components $A=T_{xx}$, $B=T_{yy}$, $H=T_{xy}$. The metric equation is
$g_{ab}\Box\Phi-\nabla_a\nabla_b\Phi-g_{ab}\Phi/\ell^2=T_{ab}$.
In these coordinates it reads

$$
N_{xx}=-DA,\quad N_{yy}=-DB,\quad
D N_{xy}-xN_x-yN_y+N=D^2 H .
$$

A possible objection is that these three equations for one field might force the observer to change in response to the marker. To test this, set

$$
\begin{array}{ll}
a_x=x A-yH,& a_y=y B-xH,\\
b_x=-A-y^2H,& b_y=H+y^2B,\\
c_x=H+x^2A,& c_y=-B-x^2H.
\end{array}
$$

Stress conservation gives $D(A_y+H_x)+2yH=0$ and $D(B_x+H_y)+2xH=0$. Substitution makes each of the three one-forms closed. They have path-independent primitives on the rectangle, determined up to three independent constants. For smooth solutions define

$$
N=a(1-xy)+bx+cy.
$$

The gradients above give $N_x=b-ya$, $N_y=c-xa$. Substitution proves all three field equations, including the traceful case. Conversely $a=(N-xN_x-yN_y)/D$, $b=N_x+ya$, $c=N_y+xa$ recover the primitives from a solution. In particular, replacing the marker by any other allowed conserved source changes only $\Phi$ with the other matter data held fixed. On the unit square the homogeneous shifts of $N$ at the four corners are $(a_0,a_0+b_0,a_0+c_0,b_0+c_0)$. Fixing three independent corner values is feasible. A fourth can impose an additional constraint. The example below satisfies even that restriction.

This construction uses no test-mass limit and no choice of which end of the patch supplies initial data. It does not imply that arbitrary stress changes preserve dilaton positivity or arbitrary boundary conditions. The construction applies to admissible alternatives. It also does not imply that the local matter solutions are uncorrelated. If global restrictions select different observer solutions for the two alternatives, those correlations need an explanation.

### A quantum corollary with explicit premises

Suppose the quantization and the allowed anchoring admit a material algebra commuting with the marker involution $Z$ that defines an unread binary measurement. An arbitrary internal change of observer variables represented by $W$ in that algebra leaves the final effect $W^{-1}EW$ in the same commutant. Thus

$$
\operatorname{tr}\!\left[\frac{\rho+Z\rho Z}{2} W^{-1} E W\right]
=\operatorname{tr}\!\left[\rho W^{-1} E W\right].
$$

This identity holds for arbitrary old entanglement, and more generally for any pulled-back effect in the commutant. It gives 50% success at equal priors even with an arbitrarily elaborate internal machine. The classical argument explains the premises in a fixed metric patch. It does not prove factorization or commutation for arbitrary gravitationally dressed operators in quantum gravity. In particular an observable located by $\Phi$ need not belong to this algebra.

## 2. A perfectly discriminating relational query with exactly zero material response

Here is an explicit way to mistake the change of a question for a change of a record.

Use $0\le x,y\le1$. The timelike geodesic connecting the two tips has $x=y=z$ by symmetry of the metric. It defines a reference line, with no physical detector placed there by hand. A gravitating massless matter field samples the entire patch. To avoid a monotone clock over the region, take two chiral observer fields
$$
\chi(x)=m-\tfrac14+\int_0^x\cos\alpha(v)\,dv,\qquad
\eta(x)=n+\int_0^x\sin\alpha(v)\,dv
$$
with smooth $\alpha=0$ for $x\le1/2$ and $\alpha=\pi$ near 1. These are solutions of the free wave equation with $A_{\mathrm O}=1$, $H_{\mathrm O}=B_{\mathrm O}=0$. Their orientation is part of the matter profile. The old offsets $m,n$ enter no derivatives. The comparison below tolerates **every** $|m|\le 1/512$ and arbitrary $n$. There is no reset or preferred bit. This is a calibrated field profile, a resource. The result makes no claim of obtaining that calibration for free.

Let $w$ be any smooth probability density with zero mean supported in $[-1/256,1/256]$, chosen as a normalized square of a bump. Use an independent chiral scalar producing either null stress
$$
\begin{aligned}
A_L(s)&=\tfrac34w(s-\tfrac38)+\tfrac14 w(s-\tfrac78),\\
A_R(s)&=\tfrac14w(s-\tfrac18)+\tfrac34 w(s-\tfrac58).
\end{aligned}
$$
Such a scalar exists since the disjoint profile amplitudes can be chosen as smooth square roots with the respective weights. Both branches have total integral one, mean $1/2$ and second moment $19/64+\int t^2w(t)\,dt$. Their dilatons follow from the solution of §1 with the **same** homogeneous data on both branches,

$$
N_i(x,y)=1-xy+\tfrac72 x+\tfrac52 y
-\tfrac{x^2}2-\tfrac{x^3y}6
-\int_0^x (x-s)(1+sy)\,A_i(s)\,ds.
$$

The two negative polynomial terms are the observer's stress contribution. The kernel is at most quadratic in $s$, so the dilatons and all derivatives agree for $x<1/8-1/256$ and $x>7/8+1/256$. In particular, one cannot recover the marker from an altered incoming affine slope. At the $(0,0),(1,0),(0,1)$ corners the dilatons are $1,7/2,7/2$. The fourth corner also agrees. Positivity throughout follows from $\int_0^x (x-s)(1+sy)A_i(s)\,ds\le 2x$ and $x^2/2+x^3y/6\le 2x/3$.

Ask for the sign of $\chi$ where $\Phi=9/4$ on the geodesic. This is a question about a configuration. There is no instruction for a detector to wait for that reading. Set

$$
F_i(z)=N_i(z,z)-\tfrac94(1+z^2)
=f(z)-\int K_s(z) A_i(s)\,ds ,
$$
$$
f(z)=-\tfrac54+6z-\tfrac{15}4z^2-\tfrac{z^4}6,\qquad
K_s(z)=\max\{0,(z-s)(1+sz)\}.
$$

For each unit shell the function $F_s(z)=f(z)+(1/2-s)z-K_s(z)$ satisfies

$$
(1-z)F_s(r)\ \ge\ (1-r)F_s(z)+(r-z)F_s(1)
\quad (0\le z\le r\le1)
$$

by concavity. Also $F_s(1)=1/12+(s-1/2)^2$. Averaging with either profile gives the same inequalities for $F_i$ since the mean is $1/2$. As $F_i(0)<0$ and $F_i(1)>0$, continuity gives a root. The chord bound shows strict positivity at every larger coordinate than any root, proving uniqueness. No choice of a “first” crossing is required.

In fact
$$
F_L(127/512)>0,\qquad F_R(129/512)<0,\qquad F_i(1/2)>0 .
$$
For the first inequality the kernel vanishes on the entire left law. For the second, a quarter of the right law has $s\le 33/256$, so the integral at $z=129/512$ is at least $(129/512-33/256)/4$. For the last inequality use $K_s(1/2)\le1/2$. Substitution in $f$ gives strict bounds. The unique locations satisfy
$$
z_L<127/512,\qquad 129/512< z_R <1/2 .
$$

It follows that $\chi(z_L)<0<\chi(z_R)$ even for the full range of old offsets. Thus the relational sign distinguishes every left configuration from every right one. If given the two branch laws $p_L=4/5$ versus $p_L=1/2$ from the [prior marker example](../../jt-autonomy/imprint/README.md), the sign would allow 65% correct guesses. This last observation uses only those probabilities. The construction does **not** derive an exact two-state quantum truncation of the smooth stresses, or prove that a physical collapse gives those two laws.

Crucially the complete profiles $(\chi,\eta)$ can be **identical on the two branches**. For the same law of the offsets, even access to the full profiles alone gives success 50%. The difference resides in which event the query selects. In a formal two-label model the resulting sign effect restricted to the calibrated data is just the left marker projector. It has operator-norm distance at least $1/2$ from any independent observer effect, since the two branches with identical observer data force the same expectation for that effect but deterministic opposite answers for the query. The constant $I/2$ attains this bound.

## 3. Implication for a physical observer

Minimal bulk coupling in the fixed patch permits a sensitive *joint question* about matter and gravity. The gravitationally selected point has not supplied an interaction capable of changing the observer's own records. Writing a law that triggers a device exactly there introduces a new dependence on $\Phi$. A construction deriving that dependence from a different physical model should vary the additional coupling in the gravitational equations too. This is why merely adding more internal complexity to minimally coupled matter, or exploiting a sharper invariant location, fails under the stated restrictions. The result has no implication that a measurement created the light cones or a direction of time.

[Local.lean](Local.lean) checks the integrability algebra, reconstruction identities, corner shifts, quantum commutant step, moment matching, shell inequalities, crossing uniqueness and sign bounds. The differential geometry, integration of closed forms, averaging and operational interpretation are written arguments. [check.py](check.py) independently checks rational shell examples and their exterior field jets, including all corners, using exact fractions.

