# A line from one state and two sets of probes

[Study 26](README.md) · [The weaker test](Arrow.md) · [Logarithmic calibration](Calibration.md) · [Two lines](LightCone.md)

Mean commutators can cancel between sectors. Test the **operator** commutators instead, using a single state to detect them. There is a sharp distinction between the two problems. The spin mixture that passes the weak test need supply no local observable algebras along its chain. Under the coverage condition below, the stronger test forces an entire line of commuting disjoint intervals. In the other direction every standard half-sided modular inclusion of a nontrivial factor supplies such tests.

This is a recognition argument using established modular reconstruction. In particular the positive translation theorem and the correspondence with a chiral net are prior mathematics. The question here is what could force their hypotheses from discrete, stationary tests.

## Data

Let $M$ be a nontrivial von Neumann factor acting on a complex Hilbert space, with a cyclic separating unit vector $\Omega$. Write $\omega(X)=\langle\Omega,X\Omega\rangle$. A factor has scalar center. Cyclicity means $M\Omega$ is dense. Separation means $X\Omega=0$ for $X\in M$ implies $X=0$. We can work with a faithful normal state in its standard representation. The choice of what an observer has access to, **the algebra $M$**, matters just as much as the state.

Use the full [fluctuation calibration](Calibration.md), $L=-\log\Delta_M$, where $\Delta_M$ is the modular operator of $(M,\Omega)$. In this convention the modular unitary used below is $\Delta_M^{-it}$. For any $\kappa>0$ use the bounded filter
$$
(\mathcal U X)\Omega = \frac{L-i\kappa}{L+i\kappa}X\Omega .
$$
The vector determines the operator uniquely. The proof below shows it exists in $M$, as do the inverse and all powers. The formula extends the centered version to constants with multiplier $-1$.

Choose two sets of bounded probes $S,B\subset M$, closed under taking adjoints. Assume **coverage** on both sides. For each set separately the two-sided filtered orbit generates $M$ as a von Neumann algebra. It suffices in the forward argument that the finite words of the corresponding continuous orbit on $\Omega$ are total. No time coordinate or Hamiltonian on a line is given.

The extra observations are the nonnegative numbers
$$
\boxed{\quad
\omega\!\left([Y,\mathcal U^n X]^*[Y,\mathcal U^n X]\right)=0
\quad(X\in S,\ Y\in B,\ n=0,1,2,\ldots).
\quad} \tag{1}
$$
They involve more than two-point fluctuations. Faithfulness gives actual commutation. All negative indices cannot vanish too. Otherwise $B$ would commute with all of $M$, contradicting its coverage. A finite cutoff, restricted probe space, or nonfaithful mixture does not license the same inference.

## Why powers suffice

Put $\alpha_t=\operatorname{Ad}\Delta_M^{-it}$. Tomita–Takesaki theory makes this an automorphism group of $M$. Here $t$ first appears as a **spectral calculation from the given pair**. For real $\lambda>0$ let
$$
R_\lambda X=\int_0^\infty e^{-\lambda t}\alpha_t(X)\,dt .
$$
This is a weak-star integral, with $\|R_\lambda\|\le 1/\lambda$. On $\Omega$ the multiplier is $(\lambda-iL)^{-1}$. Hence $\mathcal U=1-2\kappa R_\kappa$ has the asserted multiplier. Replacing $\alpha_t$ by $\alpha_{-t}$ gives its inverse. These are bounded, adjoint-preserving **linear combinations** of probes. They generally fail to preserve products, projections and positivity.

For each $X$, the weak-star closed linear spans of
$$
\{\mathcal U^n X:n\ge0\}\quad\text{and}\quad\{\alpha_t X:t\ge0\}
$$
coincide. One inclusion follows by integration, since the right span is invariant under every forward shift and its damped integral. For the reverse, rescale the continuous parameter to set $\kappa=2$. A normal real linear functional $\phi$ vanishing on all powers has to vanish on $R_{n+2}X$ for every integer $n\ge0$. Indeed the common kernel of $\phi\mathcal U^j$ for $j\ge0$ is norm closed and invariant under $R_2=(1-\mathcal U)/4$. The resolvent identity
$$
R_{\lambda+1}=R_\lambda-R_{\lambda+1}R_\lambda
$$
and $\|R_\lambda\|\le1/2$ for $\lambda\ge2$ give invariance under the next resolvent by a geometric series. **No uniform bound on the powers on $M$ is needed.**

Writing $y=e^{-t}$, these observations give all ordinary moments of $y\,\phi(\alpha_{-\log y}X)$ on $[0,1]$. Extend it continuously by zero at zero. Polynomial density gives zero everywhere. Taking real and imaginary parts proves the span identity. The reversed version holds separately. In particular the half-algebra and coverage tests are independent of the chosen $\kappa$.

## The inclusion

Define
$$
N=\{\alpha_t X:t\ge0,\ X\in S\}'',\qquad
C=\{\alpha_t Y:t\le0,\ Y\in B\}''.
$$
A prime denotes the commutant in all bounded operators. By the span argument, (1) makes $C\subset M\cap N'$. Positive shifts take $N$ into itself. We still need to show there are enough local operations.

Suppose $\xi$ is orthogonal to $N\Omega$. Take any finite word $W$ in the full continuous orbit of $S$. Shifting all its factors by the same sufficiently large $t$ places the word in $N$. Thus
$$
\langle \xi,\Delta_M^{-it}W\Omega\rangle=0\qquad(t\text{ sufficiently large}).
$$
Since $W\Omega\in\mathrm{Dom}\,\Delta_M^{1/2}$, the function extends continuously to $0\le\mathrm{Im}\,t\le1/2$, holomorphically inside. A zero boundary ray forces it to vanish identically. For example one can continue a primitive by zero below the ray and use the identity theorem. Consequently $\xi$ annihilates all such words at zero, and coverage gives $\xi=0$. The same argument for $C$ uses the opposite boundary ray, or complex conjugation after reversing the variable.

Now $\Omega$ is cyclic for $N$ and for $M\cap N'$. It separates both by restriction. $N=M$ would make the scalar center cyclic, impossible. Thus this is a **proper standard half-sided modular inclusion** with
$\Delta_M^{it}N\Delta_M^{-it}\subseteq N$ for $t\le0$.

Apply [Wiesbrock's theorem in the form proved by Araki and Zsidó, Theorem 2.1](https://arxiv.org/pdf/math/0412061#page=7). For an independent recent treatment see [Longo, 2026](https://arxiv.org/pdf/2612.15727). The operator
$$
P=\overline{(\log\Delta_N-\log\Delta_M)/(2\pi)}\ \ge0,\qquad U(a)=e^{iaP}
$$
is canonical, with the closure taken from the common operator domain. It fixes the vector in the sense $U(a)\Omega=\Omega$. Write
$$
D(r)=\Delta_M^{-i\log r/(2\pi)}\quad(r>0),\qquad M_a=U(a)M U(a)^*.
$$
Then $M_1=N$, $M_0=M$, $D(r)U(a)D(r)^*=U(ra)$ and $M_a\subset M$ for $a\ge0$. The order is strict by dilation and translation. The algebras $M_a\cap M_b'$ for $a<b$ have cyclic separating vector by the same covariance. Those of disjoint open intervals commute. [Guido, Longo and Wiesbrock, Corollaries 1.7–1.9](https://arxiv.org/pdf/hep-th/9703129#page=10) identify the corresponding strongly additive Möbius net. Sign labels for half-sidedness vary between references.

**Converse.** Given such a standard inclusion, take $S=N$, $B=M\cap N'$. Forward invariance gives (1). Negative dilations in the logarithmic parameter take $N$ to $M_a$ with $a\downarrow0$, so its two-sided orbit generates $M$. The orbit of $B$ generates an invariant subalgebra of $M$ cyclic on $\Omega$, hence all of $M$. For the last implication one can use the state-preserving conditional expectation onto a modular invariant subalgebra. Its action on $X\Omega$ is projection onto the subalgebra's cyclic space. Alternatively smear its dense vectors with Gaussians in the modular group. These are a core for $\Delta_M^{1/2}$ by Gaussian spectral cutoffs, and the smeared operators are still in the subalgebra. The two Tomita operators therefore agree. Their common conjugation sends the subalgebra and $M$ to their respective commutants, giving the reverse inclusion.

Two consequences will be useful.

* $U(a)\to|\Omega\rangle\langle\Omega|$ weakly as $a\to+\infty$. Indeed any weak operator cluster point of $U(a)XU(a)^*$ for $X\in M$ lies in every $M_b$ for $b>0$. It commutes with all dilates of $M\cap N'$, hence is the scalar $\omega(X)$. Bounded balls are weak operator compact. Apply to $\Omega$ and use density. Thus $\ker P=\mathbb C\Omega$.
* No finite matrix algebra can pass with coverage. A unitarily translated copy of a finite-dimensional algebra cannot be a proper subalgebra of itself. The infinitely many equalities and the coverage assumption have real force.

## A bounded probe on each side is enough in one model

Take the vacuum chiral $U(1)$ current, with $M$ its positive half-line algebra. We use its usual Weyl realization and geometric modular dilations. See [Longo and Witten, §3](https://arxiv.org/pdf/1004.0616#page=12), [the current model in §3.5 of Longo, Morinelli, Preta and Rehren](https://arxiv.org/pdf/1806.04967#page=12) and [Garbarz and Palau on the vacuum and interval modular actions](https://arxiv.org/pdf/2209.00035#page=6). Use the log coordinate $x=\log \xi$ on $\xi>0$. $D(e^s)$ translates the test functions in $x$ by $s$ to the right. Put
$$
f(x)=x e^{-x}\mathbf 1_{x>0},\qquad g(x)=f(-x),\qquad
X=\arctan j(f),\quad Y=\arctan j(g).
$$
Here $j(f)$ means the self-adjoint field with smearing $f(\log\xi)$ extended by zero to $\xi\le0$. The bounded observables retain the full spectral calculi of the respective fields.

For clarity about domains, the one-particle squared norm of a real smearing $h$ is proportional to $\int_0^\infty p|\widehat h(p)|^2dp$. By Plancherel and integration of differences it is also proportional to $\iint |h(\xi)-h(\eta)|^2/|\xi-\eta|^2\,d\xi d\eta$. For functions supported on the positive half-line the cross terms give twice the squared $L^2(dx)$ norm. On the positive quadrant the kernel becomes $1/(4\sinh^2((x-y)/2))$. The difference bound $\|f(\cdot+s)-f\|_2\le |s|\|f'\|_2$ bounds the result by a constant times $\|f\|_{H^1}^2$. Both displayed functions are $H^1$ limits of smooth compactly supported functions on their own open sides. Hence they are legitimate localized smearings.

The distribution identity $(1+\partial_x)^2 f=\delta_0$ gives, for smooth compactly supported $h$,
$$
h(x)=\int (1+\partial_s)^2 h(s)\, f(x-s)\,ds.
$$
This is an $H^1$ limit of finite real sums. If $h$ is supported in $x>0$ only positive translates are needed. The mirror statement holds for $g$. Taking Weyl products and strong limits, the positive orbit of the **single** $X$ generates the algebra on $\xi>1$, and the negative orbit of $Y$ generates the algebra on $0<\xi<1$. Each two-sided orbit generates $M$. Locality gives (1). Bounded probes are possible even though exact tests still need a continuum system and unbounded experimental precision.

## Scope of verification

* [Filters](formal/Filters.lean) and [OrbitSide](formal/OrbitSide.lean) prove the two implications for continuous real detectors from the resolvent estimates, recurrence and scalar differential equations. The latter follow by differentiating $e^{\lambda t}\int_t^\infty e^{-\lambda u}\phi(\alpha_u X)\,du$.
* [Rectangle](formal/Rectangle.lean), [Bend](formal/Bend.lean) and [Strip](formal/Strip.lean) prove the boundary uniqueness step from rectangle integration and analyticity. One may clamp the imaginary coordinate outside the closed strip to use the globally continuous functions in these files.
* [RayAlgebra](formal/RayAlgebra.lean), [TailTotal](formal/TailTotal.lean) and [Recognition](formal/Recognition.lean) derive properness, cyclicity and the inclusion from the orbit, coverage and analytic inputs. These use the double commutant and scalar matrix entries.
* The identification of the inputs by Tomita theory, the established translation and net theorems, the converse, mixing and the field realization are written mathematics. The numerical models below this branch test consequences, never an infinite exact silence.

The answer so far is a **local line with an energy-positive translation**, compatible with a single null coordinate of a spacetime. The modular group used to find it acts as a dilation. The filter powers, that dilation and the translations are three different operations. Calling any of them the physical time experienced by an observer would need more evidence. The [two-line experiment](LightCone.md) takes a step in that direction.
