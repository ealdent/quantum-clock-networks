# Can two imperfect tests fix the clock rate?

[Study 26](README.md) · [Exact test](Calibration.md) · [Sharp exponent and examples](SharpError.md)

Yes, in the calibration model, but the uncertainty can be much larger than the measured leakage. The exponent depends on how the two experiments are chosen. Here is one pair that allows a sharp statement **with no derivative bound on the clock**.

Use the full, orthogonal source chain of [Calibration](Calibration.md). Normalize the rate by $f(1)=1$. This fixes a unit *before* specifying the filters to be tested. Take $a=(1+\sqrt5)/2$. Use transitions with log population ratios $1$ and $a$. For each $s$ let $\epsilon_s$ be the distance of $X_s e$ to the forward span and put $\epsilon=\max(\epsilon_1,\epsilon_a)$. Write
$$
\Delta(f)=\max_{|x|\le 1+a}|f(x)-x|.
$$

**The result.** Among all odd increasing homeomorphisms of the line with this normalization,
$$
\boxed{\qquad\sup_{\max(\epsilon_1,\epsilon_a)\le e}\Delta(f)
=\Theta(e^{2/5})\qquad(e\downarrow0).\qquad}
$$
The constants are uniform in the choice of the homeomorphism. Both sides concern root mean square leakage in the original fluctuation norm. Squared leakage as the input gives exponent $1/5$.

For a finite list of measured coefficients $g_{s,k}=\langle U^k e,X_s e\rangle$, orthogonality and unitarity give
$$
\sum_{k=-m}^{-1}|g_{s,k}|^2\ \le\ \epsilon_s^2\
\le\ 1-\sum_{k=0}^{m}|g_{s,k}|^2.
$$
In particular a **finite forward approximation** can certify a small upper bound. These formulas require the underlying orthogonal and unit-norm model to be trusted. Using a finite experiment to certify the existence of an infinite chain is a different problem.

A conservative explicit version uses $0<r\le 10^{-3}$ and $10^9\epsilon\le r^5$. At the two shifts also check the coarse chord bound $D_s\le10^{-6}$ in §1. Then $\Delta(f)\le12000r^2$. These constants make the explicit version impractical as a precision prescription. The significance is the sharp asymptotic exponent and an error budget that does not silently assume a smooth clock. The extra coarse checks become automatic in the small-error limit, without a numerical threshold for that implication.

## 1. Remove the obvious translation

Use $Z(y)=(y-i)/(y+i)$ and let $m$ be normalized angular measure on the circle. Write
$$
T_s(y)=f(f^{-1}(y)+s),\quad b=f(s),\quad
G_s(Z(y))=Z(T_s(y)),\quad M_b(Z(y))=Z(y+b).
$$
$M_b$ is the fixed translation in the measured units, continued through $1$. By oddness $G_{-s}(z)=\overline{G_s(\bar z)}$, so reversing a shift preserves its leakage. Use $s=-1,a$ for the proof. Define
$$
H=G_s\circ M_b^{-1},\quad
D_s=\max_{|z|=1}|H(z)-z|,\qquad v(z)=H(z)/z-1.
$$
$H$ fixes $1,-1,Z(b)$ by the values at infinity, $-s$ and $0$. The proof uses $1\le |b|\le3$. This holds for the unit shift. For the positive shift $a$ it follows from the unit-shift estimate below and monotonicity.

**Why the coarse bound is eventually automatic.** Consider first positive shifts with $1\le b\le3$. If leakage tends to zero, take a subsequence with $b$ convergent. The increasing angular lifts $\psi:[0,2\pi]\to[0,2\pi]$ of $G_s$ fix the endpoints. Pass to a further subsequence converging at all continuity points of a monotone limit by diagonal extraction on rational arguments. This gives convergence almost everywhere and in $L^2$. The limit of the circle maps cannot be constant. On $[\pi/2,\pi]$, the lift lies between $\pi/2$ and $\pi+2\arctan3<2\pi$. On a fixed short interval just left of $2\pi$ it is at least the input angle because the shift is positive.

The limit circle map has bounded variation and all negative Fourier coefficients zero. Its distributional derivative is a finite complex measure with negative Fourier coefficients zero as well. It has no atoms. At any angle $t$ average the first $N$ negative Fourier coefficients with phases canceling their values at $t$. By the geometric sum and dominated convergence this tends to the mass of the atom at $t$. Hence there are no jumps, including across the cut. A full $2\pi$ jump of the lift would give a constant circle map. Thus the lifts have a continuous limit with the same endpoints, and by monotonicity the convergence is uniform.

The continuous limit has winding one. The Poisson extension is analytic in the disk since the negative coefficients vanish. It is continuous up to the boundary and unimodular there. The argument principle gives a single simple zero. Dividing out its Blaschke factor and applying the maximum principle to the quotient and reciprocal leaves only a constant phase. Thus the limit is a disk automorphism. Its three pinned values make it precisely the limiting $M_b$. This proves $D_s\to0$ uniformly by contradiction. Apply first to the unit transition. Once $D_1$ is small, $f(2)=T_1(1)<3$, so $1<f(a)<3$ and the argument applies to the other transition too.

This compactness argument, the passage to boundary functions and basic Fourier facts below are written mathematics. For a related rigidity result with the **half-Sobolev energy** see [Deng, Sun and Wei](https://arxiv.org/abs/2107.08521). Here the leakage is an unweighted $L^2$ error on one side, and the target is the *conjugating clock rate* for two maps.

## 2. The three pins control the low modes

Suppress $s$ and assume the coarse bound. The boundary map $H(e^{i\theta})=e^{iF(\theta)}$ has an increasing lift with $F(0)=0$ and $|F(\theta)-\theta|\le\pi/2$. Put
$$
X=\Re v=-|v|^2/2,\qquad Y=\Im v=\sin(F(\theta)-\theta).
$$
Fit the constant and first harmonics of $Y$ by orthogonal projection in $L^2(m)$,
$$
\ell=A+B\cos\theta+C\sin\theta,\qquad R=Y-\ell.
$$
Then $|A|,|B|,|C|\le 2D$.

**An energy bound from forward tests.** There is a Laurent polynomial $Q$ starting at degree $-1$ such that $\|v-Q\|_2\le 5\epsilon$ for $\epsilon>0$. Indeed approximate $G_s$ by a polynomial in nonnegative powers and precompose by $M_b^{-1}$. The change of measure costs a factor at most $20$ in squared norm, since
$$
\frac{1+y^2}{1+(y+b)^2}\le 2+2b^2\le20 .
$$
The resulting rational function is analytic on a neighborhood of the closed disk and can be approximated uniformly by polynomials there. Divide by $z$ and subtract one. At exact zero leakage the exact calibration proof already applies to the pair.

Write $Q=p+iq+U+iV$, with $p+iq$ supported at powers $-1,0,1$ and $U+iV$ at powers $\ge2$, all four functions real. The absence of a constant coefficient in $(U+iV)^2$ gives $\|U\|_2=\|V\|_2$. The low and high parts are orthogonal componentwise. Therefore
$$
\begin{aligned}
\|R\|_2^2
&\le\|Y-q\|_2^2\le2\|Y-q-V\|_2^2+2\|V\|_2^2\\
&\le4\|v-Q\|_2^2+4\|X\|_2^2\le100\epsilon^2+D^4
\le (10\epsilon+D^2)^2.
\end{aligned}
$$
These inequalities only require the energy comparisons of [HarmonicCost](formal/HarmonicCost.lean), so an alternative witness with the same comparisons works too.

**Why a narrow peak still costs energy.** Since $F$ is increasing, $Y(x)-Y(y)\le y-x$ for $x\le y$. This uses the monotonicity and unit Lipschitz constant of sine on the small-angle interval. Also $\ell$ has slope bounded by $4D$. Thus $R(x)-R(y)\le2(y-x)$. A positive maximum of magnitude $q$ persists at half strength for at least $q/4$ to the right. A negative one does so to the left. With $q=\|R\|_\infty\le4$ this gives
$$
q^3\le128(10\epsilon+D^2)^2 .
$$
At the two opposite pins $1,-1$, $Y=0$, so $|A|+|B|\le q$. At $Z(b)$ the sine coordinate has magnitude $2|b|/(1+b^2)\ge 1/2$, giving $|C|\le4q$. It follows that $D\le2\|Y\|_\infty\le12q$. Hence
$$
D^3\le 221184(10\epsilon+D^2)^2 .
$$
Absorbing the $D^4$ term using the coarse bound gives
$$
D^3\le10^8\epsilon^2,\qquad D^2\le10\epsilon,\qquad
\|R\|_2\le20\epsilon.
$$
This is the source of the smoother, order $\epsilon^{2/3}$ error. Taking that number alone as the tolerance for **every** step would lose sharpness.

## 3. Real-coordinate errors

Set $z=Z(u)$ with $u=y+b$, $Y=\Im(H(z)/z)$ and $T=T_s(y)$. Direct substitution gives
$$
|v|^2=\frac{4(T-u)^2}{(1+T^2)(1+u^2)},\qquad
T-u=\frac{1+u^2}{2}Y+\frac{T(1+u^2)}4 |v|^2.
$$
On $-1\le y\le5$, $|u|\le8$. The first equation gives $|T|\le9$ and $|T-u|\le50D$. The low term of the second is a quadratic
$$
Q_0(u)=\big(A(1+u^2)+B(u^2-1)-2Cu\big)/2.
$$
Continue $Q_0(y+b)$ constantly past the two endpoints in $y$. On the real line set
$$
p_s(y)=b-s+Q_0(y+b),\qquad E_s(y)=T_s(y)-y-s-p_s(y).
$$
Here and below the continuation convention applies to the quadratic alone. The quadratic part has magnitude at most $150D$ and Lipschitz constant at most $40D$. The remainder is bounded on the window by $33|R(\pi+2\arctan(y+b))|+1500\epsilon$. Under this substitution $dy/d\theta\le33$, so
$$
\int_{-1}^5 |R(\pi+2\arctan(y+b))|^2\,dy\le 10^6\epsilon^2.
$$

The remaining constant $b-s$ needs a check. Under $10^9\epsilon\le r^5$, the preceding estimates give $D\le r^3/10000$. The shift by $-1$ has $b=-1$, hence $T_{-1}(5/2)>1$ and $T_{-1}(4)>5/2$. By monotonicity $f(2)\le5/2,\ f(3)\le4$. We can therefore use the whole argument at $s=a$.

For $0\le x\le 1+a$ let $P(x)=x+a$ when $x<1$, and $P(x)=x-1$ otherwise. Write $k=(1+f(a))/(1+a)$ and $g(x)=f(x)-kx$. The errors $|T_s(y)-(y+b)|\le r^3/200$ imply
$$
|g(Px)-g(x)-(k-1)|\le r^3/200
$$
on both branches. At a maximum and minimum of $g$ the two signs of its increment force $|k-1|\le r^3/200$. Thus $|f(a)-a|\le r^3/2$.

Together the estimates give exactly the input to the [sharp real-coordinate theorem](SharpError.md).
$$
\|p_s\|_\infty,\ \operatorname{Lip}(p_s)\le r^3,\qquad
\int_{-1}^5 (E_a^2+E_{-1}^2)\,dy\le r^{10}.
$$
The latter follows by squaring the remainder bound using $(u+v)^2\le2u^2+2v^2$. The sharp theorem now gives $\Delta(f)\le12000r^2$. Taking $r=(10^9\epsilon)^{1/5}$ proves the asserted asymptotic upper bound. The [examples](SharpError.md#4-why-the-exponent-cannot-be-improved) give the matching lower bound.

## Proof boundary

[TwoSpectators](formal/TwoSpectators.lean) proves the explicit implication from the circular observations in [CircularData](formal/CircularData.lean) for both shifts to the uniform error bound. The input includes the coarse bound, the angle lifts and pinned values, the low-coefficient bounds and the finite energy comparisons for a trial. Constructing these inputs using the spectral representation, compactness, finite trigonometric orthogonality and forward approximation is covered by the written arguments above.

* [HarmonicCost](formal/HarmonicCost.lean), [SineDrift](formal/SineDrift.lean), [Crest](formal/Crest.lean) and [PinEstimate](formal/PinEstimate.lean) handle the energy estimate and the pins.
* [ChartError](formal/ChartError.lean), [CayleyMeasure](formal/CayleyMeasure.lean) and [RealFit](formal/RealFit.lean) check the real-coordinate identities, change of variable and drift.
* [SpectralSurvey](formal/SpectralSurvey.lean), [Locked](formal/Locked.lean) and [TransferError](formal/TransferError.lean) pass the two residuals to the finite rotation argument.
