# Which correlations preserve the original mean-power clock?

**Independence is sufficient and far stronger than necessary.** For the cubic calibration from a complete mean-power curve there is one signed combination of correlations that must vanish for the true date to be a root. We can also ask for the date to remain correct after any common linear canonical re-preparation of a wave pair. Exactly nine mixed moments must then vanish. A state can satisfy all nine while remaining correlated.

The [joint ratio](JOINT-CLOCK.md) and [two separate power distributions](PASSIVE-CLOCK.md) can dispense with these restrictions. The analysis here is for an observer retaining only the original mean-power information. It applies to the four global transform coefficients. The [four finite windows](LOG-CLOCK.md#4-four-actual-clock-windows) use a separate product-family theorem.

## One frame

Use the [original clock and transform conventions](LOG-CLOCK.md#2-four-numbers-in-the-exact-record). Put $\lambda=\log t-u$, $\beta=\mathbb E\lambda$, $z=\beta-\lambda$, $V=\mathbb E z^2$, $W=\mathbb E z^3$, $\alpha=\beta+\log k$. The observer knows $V,W$ and $k$ for this test. Average the Bessel coefficient second moments over the two real members in the state conditional on the offset,
$$
 m(z)=\begin{pmatrix}a&b\\b&c\end{pmatrix},\quad
 a=\langle A^2\rangle,\quad b=\langle(AB'+B'A)/2\rangle,\quad c=\langle B'^2\rangle.
$$
Use $\bar a,\bar b,\bar c$ for averages and $a_j=\operatorname{Cov}(a,z^j)$ and similarly for the other entries. These moments refer to the actual conditional law of the clock measurement, which need not expose a latent preparation label. Assume $\bar c>0$ and $\mathbb E[(1+|z|^3)(1+a+c)]<\infty$. Positive semidefiniteness controls $|b|$. Detector gain is common and constant.

In the third-difference version of equation (4) of the clock note the normalized germ through order three becomes
$$
 Z(s)=e^{-\alpha s}\frac{\mathbb E\{e^{zs}
       [(a+3c)+(c-a)\cos(\pi s)-2b\sin(\pi s)]\}}
                             {\mathbb E e^{zs}} .
$$
Use imaginary $s$ and derivatives in the convention of the original note. No exponential moment is needed. Differencing each basis response first gives absolute moments through order three. Translation by $z$ costs at most a constant times $1+|z|^3$, which justifies integration of these coefficients. The denominator is nonzero near zero.

Define
$$
 A_*=\bar a-4b_1/\pi+4c_2/\pi^2,\qquad B_*=\bar b-2c_1/\pi,
$$
$$
 \boxed{D=\pi^2(3a_1+c_1)-6\pi b_2+4(c_3-3V c_1)}.
$$
The four derivatives of $e^{\alpha s} Z(s)$ at zero are
$(4\bar c,-2\pi B_*,\pi^2(A_*-\bar c),D+2\pi^3B_*)$.
With $S(x)=Z_3+3xZ_2+(3x^2+\pi^2)Z_1+(x^3+\pi^2x)Z_0$, the exact score is
$$
 P(q)=S(\alpha+q)
      = D+\pi^2(3A_*+\bar c)q-6\pi B_*q^2+4\bar c q^3 .                 \tag{1}
$$
Thus $D=0$ is necessary and sufficient for the true date to be **a root**. Correlations of different signs can compensate. Zero correlations only with the first power of the offset do not suffice.

### Unique recovery and tolerance

The minimum slope is observable,
$$
 m_*=\pi^2(3A_*+\bar c-3B_*^2/\bar c)
      =3Z_2+\pi^2 Z_0-3 Z_1^2/Z_0.
$$
For $m_*\ge0$ the cubic is strictly increasing, including when its slope vanishes at one point. It always has a root, and (1) makes $D=0$ necessary and sufficient for correct recovery. For the fitted error $q$,
$$
 m_* |q|+\bar c |q|^3\le |D|,\qquad
 |q|\le d\ \Longleftrightarrow\ P(-d)\le0\le P(d).
$$
The inequality follows by factoring $P(y)-P(x)$ as $(y-x)$ times
$m_*+\bar c(y-x)^2+3[\bar c(x+y)-\pi B_*]^2/\bar c$. In particular $D$ is a signed calibration residual. It is not directly observable at an unknown true date. If $m_*<0$, a unique correct root is still possible. Factor out $q$ when $D=0$. The remaining quadratic has no nonzero real root exactly when $4\bar c(3A_*+\bar c)>9B_*^2$ or $B_*=3A_*+\bar c=0$.

A state-independent sufficient condition for monotonicity is $V\le\pi^2/12$. Indeed the average second-moment matrix of $(A-2z B'/\pi,B')$ has entries $A_*+4V\bar c/\pi^2,B_*,\bar c$. Its determinant is nonnegative, hence $m_*\ge\bar c(\pi^2-12V)$. This controls uniqueness. It does not force $D=0$. The variance condition is unnecessary if one tests the observed slope directly.

## All common canonical frames

Let
$$
 M=\operatorname{Cov}(m,z),\quad N=\operatorname{Cov}(m,z^2),\quad
 P_3=\operatorname{Cov}(m,z^3-3Vz).
$$
For a determinant-one real two-by-two matrix with rows $r,s$, use the canonical rows $\sqrt h\,r,s/\sqrt h$, $h>0$, on both real members. This is an active change of wave preparation in the fixed Bessel basis, preserving the rotation constraint. A finite-pair metaplectic transformation realizes it mathematically. Control of that transformation is extra experimental input.

Write $M(r,s)=rMs^{\mathsf T}$. The transformed residual times $h$ is
$$
 3\pi^2h^2 M(r,r)-6\pi h N(r,s)+\pi^2M(s,s)+4P_3(s,s).
$$
Use $h=1,2,3$ for each of
$$
 I,\qquad\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
 \begin{pmatrix}1&-1\\-2&3\end{pmatrix}.
$$
All nine residuals vanish **if and only if** $M=N=P_3=0$, equivalently all residuals vanish in every determinant-one frame. Three values of $h$ determine the coefficients. The three leading terms determine $M$, the three middle terms determine $N$, and then the three constant terms determine $P_3$. In this case the derivatives agree with the product calculation in every frame. Positive definiteness gives a unique correct root.

**Why nine linear tests are needed in general.** Each symmetric matrix contributes three real coordinates. These nine directions are locally available even to separable preparations. Mix four distinct translated copies of one smooth bounded-energy packet with fixed positive weights. Perturb the three conditional second moments of each wave component independently around a strictly interior quantum covariance, holding the three averaged moments fixed. Equal Gaussian pairs with [physical compensators](LOG-CORRELATION.md#constructing-the-two-preparations) realize these variations. In an entry of the matrix, the expectation of each centered degree-$j$ clock polynomial conditional on a translation $d$ is a degree-$j$ polynomial of $d$ with nonzero leading term. Including the constant polynomial gives an invertible four-point Vandermonde matrix. Thus the perturbations fill a neighborhood in all nine coordinates. Fewer than nine scalar linear residuals have a nonzero kernel there. This argument counts exact linear tests at a known date. It is not a lower bound for other observables.

**A correlated example passing every test.** Use five equally weighted packets with displacements $-2\ell,-\ell,0,\ell,2\ell$. Change each interior wave covariance by a small common symmetric perturbation times the corresponding coefficient of $(1,-4,6,-4,1)$. The fourth finite difference kills every polynomial through degree three, hence $M=N=P_3=0$. The degree-four correlation in a perturbed entry is nonzero, taking a sufficiently smooth packet so the moment exists. Even the full averaged wave covariance is unchanged. See also the [entangled example](CORRELATION-LITERATURE.md) where all conditional quadratic means are constant.

A limitation is crucial. Finding that several fitted roots **agree with one another** cannot verify the true date. In the [geometric-mixture example](LOG-CORRELATION.md) the covariance reweighting is scalar and survives every one of these transformations. All transformed curves agree with the wrong translated product. The nine-test theorem characterizes a physical preparation restriction, or a validation experiment where the true date is supplied independently.

## Verification

[Joint moments](verification/GowdyJoint.lean.in) checks normalization algebra from the averaged derivatives, the exact residual, secant, monotonicity, error inequality and tolerance equivalence. [Frame tests](verification/GowdyFrames.lean.in) checks the three-scale extraction, nine-test equivalence and equivalence to every determinant-one frame. The integral representation, covariance lower bound on the slope, quadratic discriminant case, physical examples and dimension argument are written proofs. [Scope of verification](VERIFICATION.md).
