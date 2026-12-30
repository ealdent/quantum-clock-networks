# Which reversal is actually ruled out?

A clock can have a preferred ordering of its readings under one class of allowable changes of description, yet have none under another. A complex conjugation that **fixes** every reading and one that **reverses** their order are different symmetries. This distinction changes the answer to the direction question in [Paper III](../../papers/direction-window/) and the separate time-gauge study at commit `663f3bc`.

**Findings.**

1. If a finite-rank reading sees energies with a lower bound and no upper bound, there are nonreal determinant phases around triples at arbitrarily short, **equal** spacings. This needs no differentiability, finite energy moments or condition on the commutant. Even a different lower-bounded spectrum cannot explain every such phase with the opposite orientation. This conclusion uses the sign of the complex phase.
2. Every rank-one clock has a reversing antiunitary on its orbit, including those in item 1. Under a common unknown unitary **or** antiunitary, no collection of its readings identifies the direction by itself.
3. Rank two in dimension four can do better. A real-valued comparison of three differently spaced readings can rule out both reversals. The comparison can conserve energy without a shared epoch. Four dimensions are necessary. See [the finite witness](CHIRAL.md).
4. Without an energy budget, any finite sample of a pure clock is compatible with a lower-bounded spectrum in the other direction, if the spectrum may be changed. [The energy of a backward explanation](REVERSE.md) makes this distinction quantitative.

The real parameter and the rule that translation of the readings acts isometrically remain inputs. Under the [metric theorem](RULER.md) the full set then determines the parameter up to shift, rate and reflection. This note concerns the reflection. Neither the sign convention of a particular experiment nor asymmetry of the family under a reflection entails entropy production or the occurrence of a past event.

## 1. An elementary spectral test

Use the convention $F(t)=\int e^{itE}\,d\mu(E)$ for a probability law on the real line. Define the equally spaced triangle
$$
 B_F(t)=F(t)^2\overline{F(2t)} .
$$
An energy shift cancels. A time reversal conjugates the result. In the rank-one case this is the Bargmann invariant $\operatorname{Tr}(P_0P_tP_{2t})$ with $P_t=e^{itH} P_0 e^{-itH}$. Swapping the sign convention for every time evolution conjugates all the formulas together.

**Theorem.** Suppose $\mu$ is bounded below. The following statements are equivalent.

* $B_F(t)$ is real for every sufficiently small positive $t$.
* $\mu$ is symmetric about some center, and has bounded support.
* All triples $F(s)F(t)\overline{F(s+t)}$ are real.

Only the first implication takes work. Unlike a moment expansion the proof allows a continuous or singular spectrum with infinite mean.

### Step 1. A real local triangle forces finite mean

Shift the floor to zero, let $X$ be the energy, and take the continuous phase $\theta$ of $F$ near zero with $\theta(0)=0$. There $\lvert F\rvert$ is positive. On a short interval the real triangle is positive and
$$
 \theta(2t)=2\theta(t)
$$
because both sides are close to zero. Hence $|\theta(t)|/t$ is bounded as $t\downarrow0$. Double $t$ until it enters a fixed compact subinterval away from zero. Thus $|\operatorname{Im} F(t)|\le Ct$. For all small $h>0$,
$$
 0\le \mathbb E\frac{1-\cos(hX)}{h^2 X}
 = h^{-2}\int_0^h\operatorname{Im} F(t)\,dt\le C/2 ,
$$
where the integrand is zero at $X=0$. Bounded integrands justify integration in either order before division by $h^2$. Fatou's lemma gives $\mathbb E X\le C$. Consequently $\theta(t)/t\to m=\mathbb E X$, by differentiation at zero. Repeated **halving** in the same identity forces $\theta(t)=mt$ throughout a neighborhood. In particular, for $Y=X-m$,
$$
 \mathbb E\sin(tY)=0\quad (|t|\le d)
 \tag{1}
$$
for some $d>0$.

### Step 2. A one-sided tail cannot disappear from all these tests

Here is a direct proof avoiding analytic continuation. For any positive integer $k$ and $0<h\le d/k$,
$$
 \mathbb E\frac{(1-\cos(hY))^k}{Y}=0 . \tag{2}
$$
Multiply $\sin(uY)$ by $(1-\cos(hY))^{k-1}$ for $0\le u\le h$. The product-to-sum formula produces only sines with frequencies of magnitude at most $kh$. Its expectation is zero by (1). Integrate in $u$ from zero to $h$. The quotient is defined to be zero at the origin.

The negative part of $Y$ is bounded by $m$. Divide (2) by $h^{2k}$ and use $1-\cos z\le z^2/2$ on the negative part, then Fatou's lemma on the positive part as $h\downarrow0$. It follows that
$$
 \mathbb E (Y_+)^{2k-1}\le m^{2k-1}\quad(k\ge1).
$$
A positive probability above any $b>m$ contradicts this bound for large $k$. Hence $Y\in[-m,m]$ almost surely. Its odd moments all vanish by differentiating (1), now with bounded support. Polynomials determine probability measures on a compact interval, so $Y$ and $-Y$ have the same law. Conversely reflection symmetry makes the centered characteristic function real, proving the theorem.

### Step 3. Comparing different proposed laws

Let $F$ have a floor and no ceiling on its probability support. Let $G$ be the characteristic function of **any** other law with a floor and let $c>0$ be arbitrary. Matching the normalized phases of the equal triangles in opposite directions for every small positive $t$ would imply
$$
 B_F(t)\,B_G(ct)\ \text{is real}.
$$
But this product is the equal triangle of the independent sum $X+cZ$, where $Z$ has the second law. This sum is bounded below and unbounded above. Step 2 rules it out. The independence here constructs a probability distribution in the proof. The physical clocks need not be independent.

For a complete set of readings this gives an orientation test even without fixing the rival spectrum beforehand. If we also know the magnitudes and all complex triangles in a short interval, the spectral law in a **fixed** orientation is determined up to translation among laws bounded below. Indeed the ratio of the two characteristic functions is unimodular and locally multiplicative, hence an exponential $e^{ibt}$. Shift one law by $b$. The difference of their transforms now vanishes on an interval. After moving both lower bounds to nonnegative energies by the same shift, the difference is bounded holomorphic in the upper half-plane and continuous to that interval. Schwarz reflection through the zero boundary segment followed by the identity theorem makes it vanish everywhere. Uniqueness of characteristic functions proves the assertion.

## 2. Arbitrary finite-rank questions

Take a nonzero rank-$r$ orthogonal projection $P$ on a possibly infinite-dimensional Hilbert space and any self-adjoint $H$ bounded below. Set $P_t=e^{itH}P e^{-itH}$. Require
$$
 \operatorname{Tr}\bigl(P\,\mathbf1_{(L,\infty)}(H)\bigr)>0\quad\text{for every }L.
 \tag{3}
$$
This is about the spectrum that the question **sees**. Adding unoccupied arbitrarily high levels to a symmetric finite clock does nothing. If the translates of the range of $P$ span a dense subspace and $H$ has no ceiling then (3) follows, since each spectral cutoff commutes with all the translations.

Choose an orthonormal column frame $V$ for the range of $P$ and set
$$
 F(t)=\det(V^*e^{itH}V).
$$
This is a characteristic function. In the $r$-fold tensor product take the normalized antisymmetrization of the columns of $V$. Its return amplitude under $(e^{itH})^{\otimes r}$ is precisely the determinant, by expanding the alternating sum. The generator is the sum of the $r$ energies. Every single factor has marginal $P/r$. Thus if the original floor is $b$, the sum has floor $rb$ and has positive probability above $L+(r-1)b$ whenever (3) holds. No independence of these energies has been assumed.

It follows that the finite determinant
$$
 \det\left(P_0P_tP_{2t}P_0\big|_{\operatorname{ran}P_0}\right)=
 F(t)^2\overline{F(2t)}
$$
is nonreal for some $0<t<\epsilon$ for **every** $\epsilon>0$. Under unitary conjugation its value is unchanged. An antiunitary conjugation conjugates the value. Consequently:

| Transformation acting on this family | Consequence of a nonreal determinant |
|---|---|
| Unitary fixing each reading | Allowed, e.g. the identity |
| Unitary reversing the readings | Impossible |
| Antiunitary fixing each reading | Impossible |
| Antiunitary reversing the readings | Not decided by this test |

Conjugation by a translation removes any shift of the origin. A proposed reversal by a different rate is covered by the independent-sum argument. For an operational version, $r$ independent copies of the maximally mixed state on a question's range give its exterior-power ray when projected onto the antisymmetric sector. This herald succeeds with probability $r^{-r}$, since the sector inside that range is one-dimensional. A three-copy cycle test on the resulting rays reads the real and imaginary parts in separate settings. The conditioning probability is part of the resource cost. This requires access to copies of the specified states, a stronger assumption than knowing the outcome of one query about a physical solution.

## 3. Why a pure clock always has a mirror that runs backward

On the cyclic subspace of a unit vector the spectral theorem realizes the clock as the rays of the functions $E\mapsto e^{itE}$ in $L^2(\mu)$. Ordinary conjugation carries $t$ to $-t$ for every spectral law. It extends by any conjugation on the orthogonal complement. This proves the obstruction to an orientation detectable in every Wigner frame for a pure clock. It also applies to the complementary projections. The energy operator can have a floor and no ceiling throughout this example.

In particular a nonreal triangle excludes the symmetry considered by `Chances.no_mirror` at `663f3bc`, which commutes with each question separately. That statement and `Direction.direction` are consistent. An assertion that the same nonreal triangle excludes an antiunitary **permuting** those questions by time reversal would be false. The next study gives a separate witness for that stronger demand.


## 4. Where this fits in prior work

* A test using complex products of overlaps is well established. [Rabei, Arvind, Mukunda and Simon](https://arxiv.org/abs/quant-ph/9907080) relate Bargmann invariants to geometric phase and discuss null phase curves. [Avdoshkin, Appendix B on the Plücker embedding](https://arxiv.org/pdf/2404.03234#page=11) uses exterior powers for subspaces. [Oszmaniec, Brod and Galvão](https://arxiv.org/abs/2109.10006) show how to measure cycle traces. The construction of a product or of the determinant is prior machinery.
* [Jaming and Kolountzakis, Theorem 2.2 and Lemma 2.3](https://arxiv.org/pdf/math/0207051#page=5) prove determination up to translation from the full triple correlation under several hypotheses, including compact support for an integrable real function. The local phase equation used for full triangles is familiar from this problem. [Iglói and Terdik](https://arxiv.org/abs/1307.4625) relate a real bispectrum to reversibility for linear stationary time series with their assumptions on moments and spectrum. Their spectrum and process play different roles from the energy law and return amplitude here.
* [Paper III, Proposition 9](../../papers/direction-window/paper/direction-window.tex#L392) already detects an asymmetric bounded law on at most $d$ energies by the first nonzero centered odd moment of order between $3$ and $2d-1$. The time-gauge branch `663f3bc`, `pending/time-gauge/questions/README.md`, gives a lower-bounded example with a nonreal phase. Its Lean theorem `Chances.no_mirror` assumes a map fixing the individual questions. The proposed extension is the **universal one-sided conclusion using just the diagonal of the local bispectrum**, even with no finite moments initially, including comparison against a different law. I found no source establishing that exact statement in the searches logged [here](CONSENSUS.md).
* [Time inference from spatiotemporal correlations](https://arxiv.org/abs/2311.07086) asks a different question about correlations and physical processes. The comparison here does not infer causal order from an intervention. We assume a homogeneous translation family and evaluate a symmetry of it.

The Lean chain ends at [`orientation`](ModularTime/AbsoluteFloor.lean), with pointwise lower bounds and no ceiling in probability. It proves the nonzero imaginary part of the **product** for each competitor and each window. Taking the competitor constant gives the single-law obstruction. The remaining symmetry statement for compact support, the full-triangle uniqueness argument, the exterior-power application, and the operational interpretation are written proofs. The [scalar tests](verification/orientation.py) include an infinite-mean example.

