# The information gained by adding a third optical signal

## Result and scope

For small peak energy, how much classical information does a continuum of allowed optical amplitudes add to the best binary code? For a single **real** amplitude with coherent-state outputs, the gain over the two endpoints is strictly positive, yet smaller than every power of the energy. A third signal at zero amplitude captures its entire leading term. The next gain is exponentially smaller again.

Precisely, use natural logarithms. A signal $x\in[-\sqrt t,\sqrt t]$ produces the pure coherent state

$$
|x\rangle=e^{-x^2/2}\sum_{n\ge0}\frac{x^n}{\sqrt{n!}}|n\rangle.
$$

Here $t$ is the largest allowed **mean photon number per transmitted symbol**, measured at the output. The photon number of an individual coherent state has no hard cutoff. Pure loss of transmissivity $\tau$ simply replaces the input bound $t_{\rm in}$ by $t=\tau t_{\rm in}$. There is a shared phase reference, a single real quadrature, and no excess noise. The criterion is the Holevo information, which for a pure alphabet is the von Neumann entropy of the average state. This is a classical communication result with unrestricted joint decoding in the usual memoryless model. It makes no claim about the performance of a given receiver or about quantum capacity.

Let $C(t)$ maximize that entropy over all probability measures on the interval, $C_3(t)$ over measures on $\{-\sqrt t,0,\sqrt t\}$, and $C_2(t)$ over the endpoints. Since the root overlap is $\exp[-(x-y)^2/2]$, $C_2$ is also the best value using **any** two amplitudes. $C_3$ uses three prescribed amplitudes. With $h$ the binary entropy, set

$$
b=\frac{1-e^{-2t}}2,\quad a=1-b,\quad r_0=1-\operatorname{sech}t,
\quad \delta=a(b/a)^{b/r_0}.
$$

Then $C_2=h(b)$, and as $t\downarrow0$,

$$
\boxed{C-C_2\ \sim\ C_3-C_2\ \sim\ \delta\ \sim\ t^{2/t-2}}.
$$

The ratios tend to one. The optimal vacuum probability on the three prescribed amplitudes satisfies $\varepsilon_*\sim\delta/r_0\sim 2 t^{2/t-4}$, with equal probabilities on the endpoints. Moreover,

$$
\boxed{\displaystyle C-C_3\ \sim\ e^{-2}\, t^{\,6/t^2-6/t+27/10}.}
$$

Even this much smaller correction is attainable to leading order by adding one further amplitude $x=t^2$ with a suitable tiny probability. In particular $t^2\log(C-C_3)/\log(1/t)\to-6$.

At **every** $t>0$ the full optimum is attained by a unique prior of infinite support with positive atoms at both endpoints. No finite alphabet attains it. The [optimal prior](readout/OpticalSupport.md) is singular, carried by a set of Hausdorff dimension zero. These statements distinguish exact optimality from practical optimality. For example at $t=0.05$, the first asymptotic scale $t^{2/t-2}$ is about $3.64\times10^{-50}$ nats per use. This is a scale estimate. The separate [finite-power bound](FinitePower.md) encloses the actual gain near 2.45306 × 10⁻⁵⁰ nats at that energy.

This is a separate question from optimizing over arbitrary paths. The coherent curve has length $2\sqrt t$ but endpoint separation $\arccos(e^{-2t})<2\sqrt t$. The small loss due to bending has a very different scale from the benefit of using interior symbols. A complex disk of amplitudes, an average-energy constraint, and thermal noise define different problems. See [Literature.md](Literature.md) for comparisons.

## A general theorem for symmetric pure-state signals

The two scales come from geometry at the middle of the alphabet. Suppose a unit-vector representative of the signals near zero has the form

$$
\psi(x)=E(u)+x O(u),\qquad u=x^2,
$$

where $E,O$ are norm-analytic in $u$ in a neighborhood of zero, taking values in fixed orthogonal closed subspaces. This includes analytic signals with a unitary parity symmetry in this choice of phase. Write $P_z$ for projection on a nonzero vector $z$. Assume

$$
\beta=\|O(0)\|^2>0,\qquad
\gamma=\|(I-P_{E(0)})E'(0)\|^2>0,
\qquad \eta=\|(I-P_{O(0)})O'(0)\|^2.
$$

Define $C,C_3,C_2$ as before for this family, using suprema and the prescribed amplitudes. Put

$$
e=E(t)/\|E(t)\|,\quad o=O(t)/\|O(t)\|,\quad b=t\|O(t)\|^2,\quad a=1-b,\quad
r_0=1-|\langle e,E(0)\rangle|^2.
$$

Thus $b\sim\beta t$ and $r_0\sim\gamma t^2$. Write

$$
h_e=-\log a,\qquad h_o=-\log b,\qquad B=h_o-h_e,\qquad
\kappa=h_e+bB/r_0,\qquad \delta=e^{-\kappa}.
$$

For small $t$ one has $B\sim\log(1/t)$ and $\kappa\sim(\beta/\gamma)B/t$. The conclusions are as follows.

1. $C_2=h(b)$ and $C_3-C_2\sim\delta$, with $\varepsilon_*\sim\delta/r_0$.
2. $C-C_2\sim\delta$. If $\eta>0$, then $\log(C-C_3)\sim-(\beta/\eta)B/t^2$. If $\eta=0$, the latter gain is bounded above by $\exp(-M B/t^2)$ for every fixed $M>0$ once $t$ is sufficiently small, including the possibility of zero gain.

For the coherent state, $E(0)=|0\rangle$, $O(0)=|1\rangle$, $E'(0)=-|0\rangle/2+|2\rangle/\sqrt2$ and $O'(0)=-|1\rangle/2+|3\rangle/\sqrt6$. Thus $(\beta,\gamma,\eta)=(1,1/2,1/6)$. Direct substitution gives the displayed $a,b,r_0$. Also $b/r_0=2/t-2+O(t)$ and $B=\log\coth t=\log(1/t)+O(t^2)$, proving the ratio asymptotic for $\delta$.

## Proof

### 1. Two entropy estimates

A trial self-adjoint operator $K$ bounded below with $Z=\operatorname{Tr} e^{-K}<\infty$ gives

$$
S(\rho)\le \operatorname{Tr}(\rho K)+\log Z .
$$

This is the Gibbs variational bound. In a countable eigenbasis one can also dephase $\rho$ and use classical relative entropy, so finite mean cost suffices in infinite dimension. We will use it with a uniform bound on the cost of each pure signal. The second estimate quantifies the benefit of a rare off-support signal.

Let $\rho$ have finite rank, support $P$, and smallest positive eigenvalue $m$. For a unit vector $\psi$, write $v=P\psi$, $r=1-\|v\|^2>0$ and $G=S(\rho)-\langle v,(-\log\rho)|_P\,v\rangle$, where the logarithm acts only on the support. For $0<\varepsilon<m/8$ put $y=\varepsilon r$. Then

$$
S((1-\varepsilon)\rho+\varepsilon P_\psi)-S(\rho)
=y(1-\log y)-\varepsilon G+
O\!\left(\frac{\varepsilon^2}{m}(1+|\log y|)\right). \tag{1}
$$

Here and below rank-one projections on unit vectors denote their density matrices. To see (1), restrict to the support plus the new orthogonal direction. The diagonal blocks are $A=(1-\varepsilon)\rho+\varepsilon vv^*$ and $y$, and the off-diagonal block has norm at most $\varepsilon\sqrt r$. The smallest eigenvalue $z\le y$ satisfies $0\le y-z\le 2\varepsilon^2 r/m$ by the Schur complement, since $A-z\ge m/2$. Thus $z\ge y/2$. The other eigenvalues dominate those of $A$ by interlacing and their total excess is $y-z$. For $f(s)=-s\log s$, replacing the full entropy by $\operatorname{Tr}f(A)+f(y)$ therefore costs at most $O((\varepsilon^2/m)(1+|\log y|))$. On the support,

$$
\operatorname{Tr} f(A)-\operatorname{Tr}f(\rho)
=\operatorname{Tr} f'(\rho)(A-\rho)+O(\varepsilon^2/m).
$$

Indeed scalar Taylor estimates on $[m/2,1]$, summed with squared overlaps of the two eigenbases, bound the remainder by $\operatorname{Tr}(A-\rho)^2/m\le4\varepsilon^2/m$. The linear term is $\varepsilon(r-G)$, proving (1).

### 2. The optimal vacuum weight and the three-symbol gain

The balanced endpoint average is $\rho_2=aP_e+bP_o$. Parity symmetrization improves or preserves entropy by concavity. On the three-symbol alphabet it suffices to consider

$$
\rho_\varepsilon=(1-\varepsilon)\rho_2+\varepsilon P_{E(0)} .
$$

Write $w=(I-P_e)E(0)/\sqrt{r_0}$, $P=P_e+P_o+P_w$. On this three-dimensional space take

$$
K_*=h_e P_e+h_oP_o+\kappa P_w.
$$

Both endpoints and $E(0)$ have cost $h(b)$ because $(1-r_0)h_e+r_0\kappa=h_e+b B$. The partition function is $1+\delta$. Hence $C_3\le C_2+\log(1+\delta)$. For the reverse comparison take $\varepsilon=\delta/r_0$ in (1) with $\rho=\rho_2$, $m=b$, $r=r_0$, $G=r_0\kappa$. The error divided by $\delta$ is $O(\delta(1+\kappa)/(b r_0^2))=o(1)$. Thus $C_3-C_2\sim\delta$.

Let $\rho_3=\rho_{\varepsilon_*}$ maximize the ternary entropy. The relative entropy to $e^{-K_*}/(1+\delta)$ is $\log(1+\delta)-(C_3-C_2)=o(\delta)$. Measuring $P_w$ gives probabilities $p=\varepsilon_*r_0$ and $q=\delta/(1+\delta)$. Data processing and $z\log z-z+1\ge0$ give

$$
q[(p/q)\log(p/q)-p/q+1]\le D_{\rm binary}(p\Vert q)\le o(\delta).
$$

Consequently $p/q\to1$. In fact $p/q=1+o(t^M)$ for every fixed $M>0$. The explicit lower estimate from (1) bounds the relative entropy above by $O(\delta^2(1+\kappa)/(b r_0^2))$, and $z\log z-z+1$ is quadratic near its minimum at one. The maximizing weight is interior for small $t$ and is unique by strict concavity. Differentiating the entropy at this weight shows that the costs under $K_3=(-\log\rho_3)|_P$ of each endpoint and the center are all $C_3$.

We will use $\|K_3-K_*\|=o(1)$. Indeed the odd eigenvalue is $(1-\varepsilon_*)b$. In the even block the determinant is $a(1-\varepsilon_*)\varepsilon_*r_0$ and the larger eigenvalue is $a+O(\varepsilon_*)$. Hence the smaller eigenvalue is $\delta(1+o(1))$, which is also the smallest positive eigenvalue of $\rho_3$. The even spectral projections differ from $P_e,P_w$ by $O(\varepsilon_*)$ since the even spectral gap stays bounded away from zero. This also follows directly from the two-by-two spectral projector formula. Multiplication by $\kappa$ still gives $o(1)$. The preceding estimate on $p/q$ shows in the same way that $\|K_3-K_*\|=o(t^M)$ for every fixed $M>0$.

### 3. Uniform cost deficit and leakage

Set $d=t-u$ with $0\le u\le t$, and write $Q=I-P$. All constants in this step are uniform as $t$ tends to zero. For a signal $\psi=\psi(x)$ define

$$
p_o(u)=|\langle o,\psi\rangle|^2,\qquad
r(u)=\|(I-P_e-P_o)\psi\|^2,\qquad R(u)=\|Q\psi\|^2.
$$

There are real-analytic functions $f,g$ near $(0,0)$ such that

$$
r(u)=d^2 f(t,u),\qquad b-p_o(u)=d\,g(t,u),
\qquad f(0,0)=\gamma,\quad g(0,0)=\beta .
$$

Indeed the even residual is $(I-P_e)(E(u)-E(t))$, the odd residual is $x(I-P_o)(O(u)-O(t))$, and the projections are analytic at $t=0$. The second identity follows by division of $b-u|\langle o,O(u)\rangle|^2$ by $t-u$. In particular $r_0=t^2 f(t,0)$, $b=t g(t,0)$. Subtracting,

$$
b-p_o(u)-b r(u)/r_0
=d\left[g(t,u)-(1-u/t)g(t,0)\frac{f(t,u)}{f(t,0)}\right]
=\frac{u d}{t}(\beta+O(t)). \tag{2}
$$

The two differences $g(t,u)-g(t,0)$ and $f(t,u)-f(t,0)$ are $O(u)$, which is crucial near the center.

The projection $Q$ removes $E(0),E(t),O(t)$. Hence

$$
R(u)=u d^2(\eta+O(t)).
$$

The even remainder $Q E(u)$ is $O(ud)$ by linear interpolation between $0,t$. The odd remainder is $x(u-t)Q[O'(0)+O(t)]$ and $Q O'(0)=(I-P_o)O'(0)$.

A weighted version handles infinitely many directions. Work in the closed span of the Taylor coefficients of $E,O$. In the range of $Q$ choose an orthonormal basis by Gram–Schmidt on the projected Taylor coefficients in the order
$O_1,E_2,O_2,E_3,O_3,\ldots$, skipping dependencies, with $E_j,O_j$ the coefficients of $u^j$. The basis spans because $Q E_0=0$, $Q E(t)=Q O(t)=0$ express $Q E_1$ and $Q O_0$ in the closed span of that list for $t>0$. Give the surviving basis vectors consecutive eigenvalues $1,2,\ldots$ of $N_t$. Then

$$
\langle Q\psi,N_t Q\psi\rangle\le u d^2(\eta+O(t)). \tag{3}
$$

In detail, $\|\sqrt{N_t}Q E_j\|\le\sqrt{2j}\|E_j\|$ for $j\ge2$, with the same bound for $O_j$ when $j\ge1$. Even and odd subspaces stay orthogonal. In the even sum replace $u^j$ by $u^j-u t^{j-1}$ using $Q E(t)=0$, bounding its absolute value by $(j-1)ud t^{j-2}$ for $j\ge2$. In the odd sum use $u^j-t^j$ and bound by $jd t^{j-1}$ for $j\ge2$. Norm analyticity makes the weighted remainders $O(ud)$ and $O(td)$ respectively before multiplication of the odd term by $x$. The leading odd vector $Q O_1$ is either zero or has weight one, and its squared norm is $\eta+O(t)$. This proves (3).

Finally define the cost deficit on the ternary support

$$
G_3(u)=C_3-\langle P\psi,K_3 P\psi\rangle .
$$

Replacing $C_3,K_3$ by $C_2,K_*$ gives exactly $B[b-p_o(u)-b r(u)/r_0]+\kappa R(u)$. The difference vanishes at $u=0,t$. Its second derivative in $u$ is uniformly $o(1)$ by $\|K_3-K_*\|=o(1)$, parity, and bounded derivatives of $E,O$. Linear interpolation therefore bounds the difference by $o(1)ud$. Since $\kappa=O(B/t)$, (2) now gives

$$
G_3(u)=\frac{B}{t}u d\,(\beta+O(t)). \tag{4}
$$

### 4. The gain from the rest of the interval

For any fixed $0<c<\beta/\eta$ (any finite positive $c$ if $\eta=0$), extend $K_3$ by $(c B/t^2)N_t$ on the complement. Equations (3) and (4), with $d\le t$, bound the cost of every signal by $C_3$ for all small $t$. The Gibbs bound yields

$$
0\le C-C_3\le\log\left(1+\sum_{j\ge1}e^{-jcB/t^2}\right)
=-\log(1-e^{-cB/t^2}).
$$

This is $o(\delta)$ in either case. We next sharpen the exponent into a ratio result when $\eta>0$.

### 5. The contribution from a fourth signal

Let $v_1$ be the normalized $QO(0)$ and $R_1(u)=|\langle v_1,\psi\rangle|^2$. This is a slight rotation of the first axis in (3), since $QO(0)=-tQO_1+O(t^2)$ has norm $t(\sqrt{\eta}+O(t))$. In particular $R_1'(0)=R'(0)$ for derivatives in $u$. Define $F,J$ by continuous extension of

$$
G_3(u)=\frac{B}{t} u d F(t,u),\qquad
R_1(u)=u d^2 J(t,u).
$$

Then $F=\beta+O(t)$ and $J=\eta+O(t)$, and their first derivatives in $u$ are uniformly bounded. For $J$ this follows by taking the squared inner product of $v_1$ with the analytic divided difference $(O(u)-O(t))/(u-t)$. For $F$, the contribution from (2) is
$$
\frac{g(t,0) f(t,u)}{f(t,0)}
+t\left[\frac{g(t,u)-g(t,0)}{u}-
\frac{g(t,0)}{f(t,0)}\frac{f(t,u)-f(t,0)}{u}\right].
$$
The remaining terms are $t\kappa d/B$ times the analytic divided residual $R/(u d^2)$, and the interpolation error from replacing $K_3$ by $K_*$. The divided residual and its $u$ derivative are bounded by the power series used in (3), with one further polynomial factor in the summation index for a derivative. The interpolation error divided by $u d$ is a second divided difference, bounded together with its first $u$ derivative by fixed multiples of the original second and third derivative bounds. These bounds follow by integrating the derivatives over the unit simplex, and are $o(t^M)$ for every fixed $M$ by the operator estimate in step 2.

Set
$$
k_4=\frac{G_3'(0)}{R_1'(0)}
=\frac{B}{t^2}\frac{F(t,0)}{J(t,0)}\sim\frac{\beta B}{\eta t^2},
$$
where primes denote $u$ derivatives. Then
$$
G_3(u)-k_4 R_1(u)
=\frac{B}{t}u d\left[F(t,u)-(1-u/t)F(t,0)J(t,u)/J(t,0)\right]
=\frac{B}{t^2}u^2 d(\beta+O(t)).
$$

Write $Q'=Q-P_{v_1}$. Since $Q'$ annihilates $E(0),E(t),O(0),O(t)$, both the even and the odd coefficients can now be interpolated at $0$ and $t$. In $Q'$ use Gram–Schmidt on $Q'E_2,Q'O_2,Q'E_3,Q'O_3,\ldots$ and give the resulting vectors successive weights $1,2,\ldots$ to define $N'_t$. The same series proof as in (3), using the factor $u^j-u t^{j-1}$ for both series, yields
$$
0\le R-R_1\le \langle Q'\psi,N'_t Q'\psi\rangle \le C_0 u^2d^2
$$
for a fixed constant $C_0>0$. The extension of $K_3$ by $k_4P_{v_1}$ and $(cB/t^3)N'_t$, with $0<c<\beta/(2C_0)$, therefore still has cost at most $C_3$ on every letter. It gives
$$
C-C_3\le\log\left(1+e^{-k_4}+\sum_{j\ge1}e^{-jcB/t^3}\right)
\sim e^{-k_4}.
$$

For the reverse bound take $x=t^2$, so $u=t^4$, $d=t-t^4$. We have $R\sim\eta t^6$ and
$$
k=G_3(u)/R=k_4+O(B u/t^3)=k_4+o(1).
$$
Indeed, divide the bound on $G_3-k_4 R_1$ and $k_4(R-R_1)$ by $R$. Apply (1) at $\rho_3$ with this signal and $\varepsilon=e^{-k}/R$. The error divided by $e^{-k}$ tends to zero since $m\sim\delta$ and $e^{-k}(1+k)/(m R^2)\to0$. Hence
$$
C-C_3\sim e^{-k_4}.
$$
This proves the logarithmic claim for the general class and determines the leading gain up to ratio through the derivative formula.

### 6. The explicit correction for a coherent signal

We may use $K_*$ instead of $K_3$ in the derivative for $k_4$ up to additive $o(1)$, since $R'(0)\sim\eta t^2$ and the operator discrepancy decays faster than any power. Directly from the even and odd power series,
$$
p_e(u)=\frac{e^{-u}\cosh^2\!\sqrt{tu}}{\cosh t},\qquad
p_o(u)=\frac{e^{-u}\sinh^2\!\sqrt{tu}}{\sinh t}.
$$
Thus $p'_o(0)=\alpha=t/\sinh t$, $r'(0)=(1-t)\operatorname{sech}t-\alpha$, and $R'(0)=1-\alpha$. The last identity follows from the residual odd vector $QO(0)$, as the even vacuum is already in the ternary span. Computing the derivative in step 3 gives
$$
k_4=h_e+B\,\frac{b+t b/(\cosh t-1)-\alpha}{1-\alpha}+o(1).
$$
The numerator is $1-t+t^2/3+O(t^3)$ and the denominator is $t^2/6-7t^4/360+O(t^6)$. Since $B=\log(1/t)+t^2/3+O(t^4)$,
$$
k_4=\left(\frac6{t^2}-\frac6t+\frac{27}{10}\right)\log(1/t)+2+o(1).
$$
This proves the stated second ratio.

### 7. Attainment and infinite support for real coherent states

Weak convergence of priors on the compact interval implies trace-norm convergence of the averages by continuity and uniform finite-rank approximation of the coherent projectors. Entropy is continuous here. To see it, project onto photon numbers $0,\ldots,n$ and the complement, of weight $q$. Pinching increases entropy by at most $h(q)$ by attaching a binary flag and using the entropy triangle inequality. The normalized tail contributes at most $q\,g(t/q)$, where $g(E)=(E+1)\log(E+1)-E\log E$ is the Gibbs entropy of an oscillator of mean number $E$. This bound follows by comparison with a geometric distribution. Since $q\le t/(n+1)$, both errors vanish uniformly. The finite-dimensional contribution is continuous, so compactness gives an optimizer.

The matrix entries against the vacuum determine all moments of $e^{-x^2}\,d\mu(x)$ up to known factorials. Polynomial approximation on a compact interval implies injectivity of the prior-to-state map. Strict concavity of entropy gives uniqueness, and parity gives symmetry. Any finite set of different coherent states is linearly independent by the Vandermonde determinant on its first photon components. Thus a new amplitude outside any finite alphabet has nonzero residual $r$, and (1) gives a strict increase for sufficiently small positive weight. In particular the unique optimum has infinite support. A separate [potential-theoretic argument](readout/OpticalSupport.md) shows that the optimizer is singular and is carried by a set of Hausdorff dimension zero. Whether the optimizer is purely atomic remains open here.

The capacity interpretation follows by approximating the optimizing measure by finitely supported measures and using entropy continuity. A finite signal set spans a finite-dimensional space, so the ordinary classical-to-quantum coding theorem applies on that space. For the converse, even a correlated choice of allowed input symbols over a block has average output entropy at most the sum of the individual output entropies by subadditivity. This argument assumes product coherent signals and permits collective measurements.

### 8. Both extreme amplitudes have positive probability at every peak energy

Take $A=\sqrt t>0$. For a real random amplitude $X$, write $S[X]$ for the entropy of its average coherent state. We will use two distribution-free estimates.

**Dilation.** For $s>0$ and an independent copy $X'$ of bounded $X$,
$$
S[(1+s)X]-S[X]\ge
\frac12\mathbb E\left[e^{-(X-X')^2}-e^{-(1+s)^2(X-X')^2}\right]. \tag{5}
$$
First suppose the prior is finite, with values $x_i$ and probabilities $p_i$. Its weighted Gram matrix has entries $G_{ij}=\sqrt{p_i p_j}\exp(-(x_i-x_j)^2/2)$ and the same nonzero spectrum as the average state. Dilating multiplies each entry by $\exp(-((1+s)^2-1)(x_i-x_j)^2/2)$. Thus the new matrix is the average of $UGU^*$ with diagonal $U_{ii}=\exp(i Z x_i)$ for a centered normal $Z$ of variance $(1+s)^2-1$. Since $-u\log u+u^2/2$ is concave on $[0,1]$, its trace functional is concave. Applying Jensen's inequality gives at least half the loss of purity as an entropy gain. Computing both purities proves (5). Finite approximation on a bounded interval and the continuity just proved extend it to every bounded prior.

**Moving amplitudes.** For each finite $M>0$ there is $L_M<\infty$, independent of the number of signals and of their weights, such that any coupling of $X,Y$ in $[-M,M]$ satisfies
$$
|S[X]-S[Y]|\le L_M(\mathbb E|X-Y|^2)^{1/2}. \tag{6}
$$
First take a finite joint distribution on pairs $(x_i,y_i)$ with probabilities $p_i$. Along the linear interpolation let $V$ be the synthesis matrix with columns $\sqrt{p_i}\,\psi((1-r)x_i+r y_i)$, $0\le r\le1$. Here $\psi(x)=|x\rangle$. Its derivative satisfies $\|\dot V\|_{\rm HS}^2=\sum p_i|y_i-x_i|^2$, since $\|\psi'(x)\|=1$ by differentiating the overlap kernel. For $0<q\le1$ take $f_q(u)=-u\log(u+q)$. Differentiating the finite Gram trace and applying Hilbert–Schmidt Cauchy–Schwarz gives
$$
\left|\frac{d}{dr}\operatorname{Tr}f_q(V^*V)\right|
\le 2\|\dot V\|_{\rm HS}
\left(\sum_j \lambda_j |f'_q(\lambda_j)|^2\right)^{1/2},
$$
where $\lambda_j$ are the positive eigenvalues of $V^*V$ in descending order. This derivative is valid through eigenvalue crossings and rank changes since $f_q$ is smooth in a neighborhood of $[0,1]$.

Uniformly in $q$, $|f'_q(u)|\le |\log u|+2$ for $0<u\le1$. For a finite absolute constant $K$, $u(|\log u|+2)^2\le K\sqrt u$. Projection of $VV^*$ onto the first $n$ photon levels gives $\lambda_{n+1}\le\sum_{j>n}\lambda_j\le e^{M^2}M^{2n}/n!$, by the coherent-state series. Thus one may take
$$
L_M=2\left(K e^{M^2/2}\sum_{n\ge0}M^n/\sqrt{n!}\right)^{1/2}.
$$
Integrate, send $q\downarrow0$ at fixed finite alphabet, and then approximate any bounded joint law by finite ones to prove (6).

**Apply both estimates to the maximizing prior.** Let $X$ have this law. For $0<s<1$ let $Y$ be $(1+s)X$ clipped to $[-A,A]$. Optimality gives $S[Y]\le S[X]$. By (5) and (6),
$$
\frac12\mathbb E\left[e^{-(X-X')^2}-e^{-(1+s)^2(X-X')^2}\right]
\le L_{2A}\,s A\sqrt{\Pr\{|X|\ge A/(1+s)\}}.
$$
Divide by $s$ and let $s\downarrow0$. The left side converges to $\mathbb E[(X-X')^2 e^{-(X-X')^2}]>0$ since the optimal prior is nonconstant. The events on the right decrease to $\{|X|=A\}$. Therefore
$$
\Pr\{|X|=A\}\ge
\left(\frac{\mathbb E[(X-X')^2 e^{-(X-X')^2}]}{L_{2A}A}\right)^2>0 .
$$
Symmetry gives a positive atom at each endpoint. This proof establishes atoms even though the alphabet is infinite and the information density need not be regular at the boundary.

## A finite-energy check of the three-symbol effect

[Optics.lean](Optics.lean) checks the following independent scalar bounds, which retain the small difference between the two entropies without subtracting them numerically. Let $r=r_0$, $d=\delta$, $A=a+\varepsilon(b-r)$. In the basis $e,w$ the even block has diagonal $A,\varepsilon r$ and squared off-diagonal magnitude $\varepsilon^2 r(1-r)$. Its eigenvalues have the form $x=A+s$, $z=\varepsilon r-s$ with $s\ge0$. The odd eigenvalue is $y=b-\varepsilon b$. From the determinant,

$$
s(A-\varepsilon r+s)=\varepsilon^2 r(1-r).
$$

For $D(p,q)=p(\log p-\log q)-p+q$ and $J=S(\rho_\varepsilon)-C_2$, direct expansion gives the exact identity

$$
d-J=(\log a-\log d)s+D(x,a)+D(y,b)+D(z,d).
$$

The proof uses $r(\log a-\log d)=b(\log a-\log b)$. The scalar bounds $(\sqrt p-\sqrt q)^2\le D(p,q)\le(p-q)^2/q$ give $J\le d$ whenever $d\le a$. At $\varepsilon=d/r\le1$ they give

$$
d-J\le(\log a-\log d)s+
  \frac{(\varepsilon(b-r)+s)^2}{a}+\frac{(\varepsilon b)^2}{b}+\frac{s^2}{d}.
$$

For $A-\varepsilon r\ge1/2$, $s\le2\varepsilon^2r$. Together these estimates give a directly evaluable error bound and another proof of $C_3-C_2\sim d$. For any nearly optimal choice with $d-J=o(d)$, the same identity forces $(\sqrt z-\sqrt d)^2=o(d)$ and $s=o(d)$ in the low-energy regime. This yields $\varepsilon r\sim d$.

## Status

The finite-energy scalar identities, inequalities and stability bound are formalized given the displayed spectrum and determinant relation. The reduction to that spectrum, limits, uniform estimates and infinite-dimensional optimization are analytic proofs. The results have not been independently peer reviewed. The optical asymptotics concern a fixed family, and do not depend on the proposed general graph theorem. The broadest physical interpretation requires the pure single-mode coherent-state model and the stated amplitude restriction.
