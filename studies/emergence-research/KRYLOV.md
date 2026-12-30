# Which changes can a stationary ground state display?

**Candidate result.** An observer uses the clock reading and its first $r-1$ derivatives as an $r$-dimensional space in which to compare conditional states. Every possible spectrum of relative energies and every positive population vector can be prescribed subject to **one** constraint. The lowest population must strictly exceed the ratio
$$
 \beta=\frac{\Pr(\text{reading ray in the ground state})}
                 {\Pr(\text{reading space in the ground state})}.
$$
The relative energies, populations and $\beta$ then determine even the common energy offset above the global ground. If $\beta\ge 1/2$, this rules out perfectly distinguishable states at different dates in every finite dimension. **One spare direction removes the restriction on perfect distinguishability.** This holds even with the same two probabilities, and even if all the lower derivatives still have to fit. The change concerns how the space is chosen. It need not entail a small change of that space in operator norm.

[From one binary comparison](COMPARISON.md) · [Sharp bound in Lean](ModularTime/SharpSignal.lean) · [One spare direction in Lean](ModularTime/OneExtra.lean)

## 1. Experiment and conventions

Use $H\ge 0$ with a simple ground vector $g$ of norm one at energy zero, a unit reading $f$ and the family $e^{-itH}f$. Take
$$
 S=\operatorname{span}\{f,Hf,\ldots,H^{r-1} f\},\quad P=P_S,\quad
 \alpha=|\langle g,f\rangle|^2,\quad p=\|Pg\|^2,\quad
 0<\alpha<p<1.
 \tag{1}
$$
Assume $r\ge2$, $\dim S=r$, $f\in\operatorname{Dom}H^r$. At $p=1$ the conditional state is stationary. For $r=2$, (1) gives exactly the tangent space in [the comparison model](COMPARISON.md). Higher orders use a further rule, taking the span of derivatives through a specified order. This span does not depend on smooth choices of phase, origin or affine change of the unit of time.

Transport the selected state at $t$ back through the selected spaces along the intervening readings, as in [the projection experiment](COMPARISON.md). In the limit the state at the reference date is $e^{-ith}\psi$, where
$$
 h=PH|_S,\qquad \psi=Pg/\sqrt p.
$$
Indeed $P e^{-iuH}|_S=I-iuh+o(u)$ in norm by finite dimensionality and the domain assumption. Telescoping the product of contractions proves the assertion. **The signal** is
$$
 D(t)=1-|\langle\psi,e^{-ith}\psi\rangle|^2
     =1-\left|\sum_i q_i e^{-it x_i}\right|^2,
 \tag{2}
$$
where $x_i$ are the eigenvalues of $h$ and $q_i$ the populations of $\psi$. This is the conditional probability to leave the initial ray. For joint success including selection multiply by $p$. The same comparison makes sense for other transported subspaces, including those in section 5.

The compression is strictly positive. A zero direction would have zero quadratic form under $H$ and would bring $g$ into $S$. Also $h^k f=H^k f$ for $0\le k<r$, so $f$ is cyclic for $h$. Thus its eigenvalues are distinct and we use increasing order $0<x_1<\cdots<x_r$.

## 2. Exact inverse theorem

For fixed $\alpha,p$ and strictly positive $q_i$ summing to one, set
$$
 \ell_i(x)=\prod_{j\ne i}\frac{x_j}{x_j-x_i},\qquad
 K(x,q)=\sum_i\frac{\ell_i(x)^2}{q_i}.
$$
Then the full answer for prescribed **absolute** energies is
$$
 \boxed{\quad K(x,q)=p/\alpha.\quad}
 \tag{3}
$$
There are no zero populations. For prescribed **gaps** $0=y_1<y_2<\cdots<y_r$ the full answer is
$$
 \boxed{\quad q_1>\alpha/p.\quad}
 \tag{4}
$$
If (4) holds there is exactly one $s>0$ with $x_i=s+y_i$ satisfying (3). These results characterize a changing pure-state orbit under unitary equivalence, including its speed if the unit of time is kept fixed. They assume the internal spectral data are specified. One real return probability alone need not identify these data.

**Necessity.** Choose phases so $\langle g,f\rangle=\sqrt{\alpha}$. In the eigenbasis of $h$ write $c=f$ and $d=\psi$. For every polynomial $F$ of degree $<r$,
$$
 \sum_i\overline d_i c_i F(x_i)=\langle\psi,F(h) f\rangle
 =\sqrt\beta F(0).
$$
Evaluate the cardinal interpolation polynomials to obtain
$\overline d_i c_i=\sqrt\beta\,\ell_i(x)$. All entries are nonzero. Normalization of $c$ proves (3). In particular $\ell_1>1$, giving (4). For fixed gaps the numerators in each $\ell_i^2$ are products of increasing nonnegative factors, the denominators are constant, and the first term grows strictly to infinity from $1/q_1$ at $s=0$. This proves the offset assertion.

**Sufficiency.** Given (3), take $h=\operatorname{diag} x_i$, $d_i=\sqrt{q_i}$,
$c_i=\sqrt\beta\,\ell_i/d_i$. These unit vectors obey the full polynomial identity. A single extra ambient dimension suffices. Set
$$
 \gamma=\sqrt{p/(1-p)},\quad
 H=\begin{pmatrix}h&-\gamma h d\\-\gamma d^*h&\gamma^2d^*h d\end{pmatrix},
 \quad g=(\sqrt p\,d,\sqrt{1-p}),\quad f=(c,0).
 \tag{5}
$$
The quadratic form at $(v,a)$ is $\|h^{1/2}(v-\gamma a d)\|^2$. The kernel is exactly $\mathbb Cg$. The mixed moments give $H^k f=(h^k c,0)$ through $k=r-1$, so Vandermonde interpolation gives precisely $S=\mathbb C^r\oplus0$. The $r$th power has nonzero last entry since interpolation of $X^r$ at zero misses by the nonzero product of the nodes. Hence $f$ is cyclic for $H$ too. The stated $\alpha,p,h,q$ all follow. This realization has the least possible ambient dimension since $p<1$.

## 3. Sharp signal

For fixed $0<\alpha<p<1$ and each $r\ge2$, optimizing (2) over the systems in (1) and all comparison intervals gives
$$
 \sup D=\begin{cases}
 1,&\beta<1/2\quad\text{(maximum)},\\
 1-(2\beta-1)^2,&\beta\ge1/2\quad\text{(strict supremum)}.
 \end{cases}
 \tag{6}
$$
Indeed the return amplitude has modulus at least $2q_1-1$. Set $q_1=1/2$ if permitted, or take $q_1$ down to $\beta$ from above. Distribute the remaining weight positively and take all other relative energies to be distinct odd multiples of a fixed $\Delta>0$. Equation (4) realizes these data. The remaining phases agree in opposition at $t=\pi/\Delta$.

With $\alpha=1/2,p=2/3$, the upper limit is $3/4$, compared with the $3/19$ attained in the flat density example. The simplest way of approaching the limit at these same probabilities uses $r=2$ and $q_1\downarrow3/4$. A fixed larger $r$ allows the very same supremum. This is a statement about the class of systems. Enlarging the subspace on a *given* system also changes $p$ and the spectrum.

## 4. When the space contains fewer derivatives

Let $1\le m<r$. Now only $f,Hf,\ldots,H^{m-1}f$ have to belong to $S$. Keep the simple positive $x_i$ and strictly positive $q_i$ as prescribed data. Define the classical Christoffel function
$$
 \lambda_m(z)=\min_{\deg F<m,\ F(z)=1}\sum_i q_i |F(x_i)|^2 .
$$
Then existence is equivalent to $\beta\le\lambda_m(0)$. For $m=r$ equality is required and $\lambda_r(0)=1/K(x,q)$. Indeed the constraints on $c$ specify its projection onto the $m$-dimensional space of vectors $F(h)d$. The squared norm of this projection is the squared norm of the functional $F\mapsto\sqrt\beta F(0)$, namely $\beta/\lambda_m(0)$. Complete to a unit vector in the orthogonal complement when available, and use (5). For $m>1$ and prescribed gaps, the criterion with unknown positive offset becomes $\beta<\lambda_m(0)$ computed on the **gaps**. The inverse Christoffel function at $-s$ is the sum of squares of the first $m$ orthonormal polynomials there. Each nonconstant one has all zeros strictly inside the support interval, so the sum increases strictly and without bound for $s\ge0$. For $m=1$ the function is identically one.

## 5. A single spare direction

For **every** $r\ge3$ and $0<\alpha<p<1$ one can have
$$
 H^j f\in S\quad(0\le j<r-1),\qquad H^{r-1}f\notin S,\qquad D(t)=1.
 \tag{7}
$$
Here is the construction formalized in Lean. Put $m=r-1$, $b=\sqrt\beta$. Take $m$ distinct nonnegative even integers $y_i$, including $y_1=0$. Choose positive probabilities $u_i$ with $u_1=\beta$. Write $\ell_i(s)$ for the cardinal coefficients at zero on $y+s$. Let $\epsilon=1/(n+1)$, $n$ a large integer. Use one extra index $*$ and set
$$
 \begin{array}{c|cc}
 & * & i=1,\ldots,m\\\hline
 x & \epsilon & 2\epsilon+y_i\\
 q & 1/2 & u_i/2\\
 d_j c_j & a & b\ell_i(2\epsilon)-a\ell_i(\epsilon)
 \end{array}
$$
where $d_j=\sqrt{q_j}$. Interpolation gives the required mixed moments through order $m-1$. The first term of the last row contributes $a F(\epsilon)$, cancelled by the last term by applying interpolation to $F(X+\epsilon)$. At $a=b/2$ the squared norm of $c$ tends to $(1+\beta)/2<1$ as $\epsilon\to0$. At $a=-1$ it is at least two. Continuity gives a unit solution with $a<b/2$. It must fail the next mixed moment. Otherwise full interpolation at the $r$ nodes forces $a=b\ell_*(x)>b$. Use (5). The last component of the first omitted power is now nonzero. The previous powers are linearly independent since a dependence would terminate the sequence before escape. At $t=(n+1)\pi$ the two columns have opposite phases, hence the signal is one.

These are exact examples, with no uniform budget on the spread of energies measured in inverse comparison intervals. A restriction on that budget is substantive. A choice of the extra direction is also substantive. The comparison test by itself singles out its tangent space. It does not require an observer to add this particular direction.


## 6. Exact realizations on a nonrepeating line

The finite models establish reachability but may have recurrences. [A general linear construction](REALIZATION.md) now covers any number of spare directions, even with a strict upper energy budget. Here is an independent argument for the two cases above. Both the inverse theorem and the one-spare-direction examples can be realized with **exactly the same finite compression, state and probabilities** in the bounded positive density construction of [section 7 of the comparison note](COMPARISON.md#7-how-special-is-this-example). Constants bounding the density can depend on the example. Keep the atom of the ambient measure at zero of mass one and put $f(x)=\sqrt\alpha e^{-x/2}$. We choose $w$ so the spectral law of $f$ is
$$
 d\rho=\alpha\,d\delta_0+\eta(x)\,dx,\qquad
 w(x)=e^x\eta(x)/\alpha,\qquad 0<\inf w\le\sup w<\infty.
$$
Select the comparison line with ground probability $\alpha$ (equal weights when $\alpha=1/2$). The nonzero-frequency part of the law has positive density everywhere. The family never repeats and its phases generate the usual translations.

**Fully generated space.** In (5), the positive part of the spectral measure of $f$ has $r$ distinct positive atoms with positive weights by cyclicity. Keep the atom at zero fixed. Matching moments of the positive part from order zero through $2r-1$ preserves all Gram and energy pairings of $H^j f$ for $j<r$. Their ground components are fixed as well. The Jacobian of these $2r$ moments in the positive positions and weights is invertible. A row dependence gives a polynomial of degree at most $2r-1$ vanishing with its derivative at all $r$ nodes. Replace each atom by a smooth compactly supported unit bump of width $\delta$ times its weight and add $\delta e^{-x}$ on the positive axis. The maps of moments extend smoothly to width zero by integrating the polynomial at (position $+\delta$ times a fixed variable). The implicit function theorem adjusts positions and weights for small positive $\delta$, preserving positivity and all required moments. This gives the claimed $w$.

**One spare direction.** Here a scalar moment match alone would miss matrix elements. Write $m=r-1$. Use a real $v\in S$ completing $f,\ldots,H^{m-1}f$ to a basis of $S$, and fix its component on $g$. The following argument supplies enough freedom to match the mixed moments as well.

1. Enlarge (5) by one row and column with off-diagonal vector $w_0$ perpendicular to $g$ and to $f,\ldots,H^{m-2}f$. Choose $w_0$ with nonzero projections on **all** positive eigenvectors of (5). To see this, (5) has simple spectrum by the arrowhead form with distinct poles and nonzero couplings. The projection of $f$ off $g$ has support on at least $m$ positive energies since $g\notin S$ and the first $m$ powers are independent. No single positive eigenvector lies in the forbidden span. It would require a polynomial of degree $\le m-2$ to vanish at at least $m-1$ of those energies without vanishing identically. Avoid a finite union of proper subspaces.
2. Choose a sufficiently large diagonal entry $L$. The enlarged operator has the same simple ground by completing a square on $g^\perp$. It preserves the powers through $m-1$, all pairings on $S$, and the escape of the next power. In the old positive eigenbasis it is again an arrowhead matrix with every coupling nonzero. Every positive eigenvector is outside $S+\mathbb R g$ since its new coordinate is nonzero. For all but finitely many such $L$, $f$ is cyclic. Indeed the positive eigenvalues avoid the old poles $\lambda_j$ and the overlaps, up to nonzero factors, are $\sum_j f_j w_{0j}/(x-\lambda_j)$. This nonzero rational function has finitely many roots and each root forbids at most one value of $L$ by the last eigenvector equation.
3. At its $r+1$ positive nodes let the weights be those of $f$ and put $z_i=v_i/f_i$. We must preserve the integrals of $x^j$, $zx^j$ and $z^2 x^j$ through degrees $2m-1,m,1$ respectively. The Jacobian in positive weights, locations and $z_i$ has full row rank. A row dependence gives $A(x)+2zB(x)+z^2 C(x)$ with those degree bounds, vanishing with both first partials at all node pairs. Thus $AC-B^2$ has double zeros at every node (differentiate and use $B=-z_i C$, $A=z_i^2 C$ there). Its degree is at most $2m$, so it is identically zero. If $C=0$, then $B=0$ and $A$ has too many double roots. Otherwise $C$ divides $B$, and $R=-B/C$ has degree at most $m-1$ by $A=R^2 C$. Thus $z_i=R(x_i)$ with at most one exception. It follows that $v-R(H)f$ lies in the span of $g$ and at most one positive eigenvector. The latter is outside $S+\mathbb Rg$, and $g\notin S$, contradicting the choice of $v$.
4. Smooth the positive atoms and add the small exponential background as before. Use a smooth function $z(x)$ equal to the adjustable $z_i$ on disjoint fixed neighborhoods of the nodes and zero outside slightly larger disjoint neighborhoods. Full row rank allows the same implicit adjustment. On the positive half-line set $v(x)=z(x) f(x)$. The exact Gram and energy forms and ground components now agree. The first omitted power still escapes since its projection onto the model subspace has nonzero mixed constraint failure, as explained just below.

For that last point, if $H^m f$ belonged to the new space, it would have to equal $h^m f$, whose pairing with $Pg$ is nonzero by the failed mixed moment. But $\langle g,H^m f\rangle=0$. This also shows why preserving the finite forms suffices here. The spare vector remains additional observer data. This construction does not show how to extract that vector from the yes/no comparison alone.


## 7. What is established in earlier work?

* The reduction from Krylov spaces to polynomials and the use of cardinal factors in Ritz vector estimates are old. See [Saad (1980)](https://doi.org/10.1137/0717059) [C257-4] and [Johnson and Kennedy, sections 4–5](https://arxiv.org/pdf/1110.3034) [C257-1]. The minimizing polynomial definition of the Christoffel function, its sum of squares formula and the use of spectral measures are standard. See [Simon on Christoffel–Darboux kernels](https://arxiv.org/abs/0806.1528). The identity leading to (3) is an interpolation identity.
* [Qu](https://arxiv.org/abs/2512.15857) [C251-4] and [Chowdhury and Mahapatra](https://arxiv.org/abs/2607.05294) [C251-1] study orthogonal polynomial representations and changes of initial vectors for physical Krylov dynamics. [Knyazev](https://arxiv.org/abs/2612.00429) [C262-1] studies, among other questions, self-adjoint extensions and leakage for repeated observations. The inner products fixed in (1), the projected ground probabilities of each level and the reachability question (4) are the distinctive constraints here.
* Turning finite moments into densities has a general literature. See [di Dio](https://doi.org/10.1007/s00013-025-02175-1) [C261-1]. The scalar argument in section 6 is elementary. The mixed version has to give a single energy coordinate with both $f$ and $v$ represented, and the same positive atom. A general positive matrix of measures does not directly provide this.
* The intended new content is the exact selection and realization result for the *projected ground state*, the sharp signal consequence, and the effect of a single extra direction. Each has a direct mathematical formulation above. Attribution priority is provisional. [The bandwidth problem](BANDWIDTH.md) separates the cost in energy range and time from these dimension statements.

## 8. What Lean verifies

The proofs are in `ModularTime.Krylov`. They start in the spectral coordinates, so the general spectral theorem, compression of an unbounded operator, the continuum realizations and continuous projection experiment are written arguments here. The specific two-dimensional projection experiment has its own [limit proof](ModularTime/Observed.lean).

| Step | Lean entry points |
|---|---|
| Complex mixed moments, coefficient formula, positive populations and normalization | [Extrapolate](ModularTime/Extrapolate.lean), [GroundWeight](ModularTime/GroundWeight.lean), [Heavy](ModularTime/Heavy.lean) |
| Strict monotonicity, range, iff and uniqueness of the offset | [Offset](ModularTime/Offset.lean), [Calibrate](ModularTime/Calibrate.lean), [`possible`](ModularTime/AllowedOrbit.lean) |
| Real symmetric positive operator, simple kernel, powers, span and every allowed construction | [StateExtension](ModularTime/StateExtension.lean), [Cyclic](ModularTime/Cyclic.lean), [`construct`](ModularTime/AllowedOrbit.lean) |
| Modulus bound, attainable family, maximum or strict supremum over the spectral data | [Visibility](ModularTime/Visibility.lean), [Aligned](ModularTime/Aligned.lean), [SharpSignal](ModularTime/SharpSignal.lean) |
| Mixed moments with one direction left, normalization by continuity and orthogonality | [Slack](ModularTime/Slack.lean), [SlackPrice](ModularTime/SlackPrice.lean), [TwoBands](ModularTime/TwoBands.lean) |
| Powers through the declared order and escape at the next order, ground, compression, signal one | [FirstFailure](ModularTime/FirstFailure.lean), [EscapePlan](ModularTime/EscapePlan.lean), [`Extra.one_more`](ModularTime/OneExtra.lean) |

The real constructions extend by complex linearity. The minimization for general $m$ in section 4 is a written argument. [Numerical checks](verification/krylov.py) test the ambient operators, including the mixed moment Jacobian.

