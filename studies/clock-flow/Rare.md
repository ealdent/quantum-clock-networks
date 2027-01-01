# The cost of exposing an order by a rare outcome

[Study 26](README.md) · [Unbounded ratios](Ratio.md) · [Absolute discrepancies](Undamping.md)

Use $P,Q\ge0$, $A=e^{-P}$, $B=e^{-Q}$. All energies are dimensionless, with the two chosen steps absorbed into the two generators. The experiment begins in a unit vector $x$. Only the *initial* mean energy is budgeted.

Let $\mathcal R(E)$ be the supremum, over generators and states with $\langle P+Q\rangle_x\le E$, of the **probability ratio**
$$
\frac{\|BAx\|^2}{\|ABx\|^2}.
$$
The mean is a sum of quadratic forms. No commutation is assumed. The same answer below holds if we restrict to opposite standard modular inclusions of a common factor.

## Result

$$
\boxed{\displaystyle \mathcal R(E)\sim\exp\!\left(\frac{e^{E-1}+E+1}{2}\right).} \tag{1}
$$
The ratio of the two sides tends to one. This precision needs the $E+1$ correction inside the exponent.

More explicitly, put $Z=e^{E-1}$, $v=(E+2)/\sqrt Z$, $M=(Z+E+1)/4$, $d=1000(E+2)v$. For $E\ge64$,
$$
e^{2(M-d)}\le\mathcal R(E)\le e^{2(M+d)}.
$$
Monotonicity gives finiteness for every finite energy. The lower bound works as a supremum of preparations in **one fixed, countably generated species family** in [the common modular laboratory](Undamping.md). A general fixed incompatible pair need not reach this envelope. The [unbounded-ratio result](Ratio.md) for such a pair allows unrestricted inputs, with no rate in energy.

A decisive cancellation is possible. Filtering with $B$ turns the input to face an enormously expensive direction for $P$. The input itself has only a tiny overlap with that direction. Reversing the order spoils the cancellation. This gives a large ratio with a very small denominator. The observation is fragile to state preparation and often unusable by direct counting.

## An example at every budget

Let $s\ge0$ solve $E=1+s/(1+e^{-s})$ and set $t=e^{-s},\ u=\sqrt t,\ h=(1+t)^2/(4t)$. Use real two-component vectors
$$
x=\frac{(1,u)}{\sqrt{1+t}},\qquad n=\frac{(u,1)}{\sqrt{1+t}},\qquad
P=h nn^\top,\qquad Q=\operatorname{diag}(s,0).
$$
Then $Bx=u n$, $\langle P\rangle_x=1$, $\langle Q\rangle_x=E-1$. With $a=e^{-h}$ the probabilities are
$$
\|ABx\|^2=t a^2,\qquad
\|BAx\|^2=t\,\frac{t(1-t+2ta)^2+(1-t-2a)^2}{(1+t)^3}.
$$
The second is at least $t e^{-48t}$ for $t\le1/128$, using $a\le4t$. Also $s=(E-1)(1+t)$ gives $h\ge M-(E-1)^2t/4$. These estimates give the lower bound.

For the modular realization take (3) of [Undamping](Undamping.md) at $\lambda=1$ with $C,D_0$ tending to these two matrices. First reduce the generators by a common factor arbitrarily close to one, leaving strict room in the budget. Add sufficiently small positive multiples of the identity. Approximate by positive definite real symmetric matrices with rational entries. Every probability and mean at this fiber is continuous and the denominator is strictly positive. Choose a sufficiently narrow, normalized packet near $\lambda=1$ with constant species vector $x$. The mean remains within budget and the probabilities approach those of the example. Use one pair of species for each rational matrix pair in a single countable direct sum. It is essential that the approximation can be arbitrarily accurate **at each fixed $E$**. There is no claim of uniform packet width or bounded preparation complexity.

Some probabilities from the exact two-component models are shown below. These examples use smaller budgets than the conservative uniform theorem.

| $E$ | $\log_{10}\|ABx\|^2$ | $\|BAx\|^2$ | $\log_{10}$ ratio |
|---:|---:|---:|---:|
| 6 | −35.92 | 0.006354 | 33.72 |
| 8 | −243.12 | 0.000903 | 240.08 |
| 10 | −1765.86 | 0.000123 | 1761.95 |

With an angular perturbation of order $10^{-12}$ the first probability increases by more than five orders of magnitude in all three examples. The other changes by less than $10^{-8}$ in relative terms. The [independent check](checks/rare.py) uses matrix exponentials at up to 1,100 decimal digits and scaled expressions out to $E=180$.

## Upper bound, first filter

Write $q=\langle Q\rangle_x$, $p=E-q\ge\langle P\rangle_x$. Let $\beta=e^{-s}$ be the random variable in the scalar $Q$ spectral law of $x$, with expectation denoted by brackets. Put
$$
\epsilon=e^{-q},\quad b=[\beta],\quad r=[\beta^2],\quad f=[\beta^2(1-\beta)],\qquad
k=b/r,\quad c=b^2/r,\quad m=1/c.
$$
Thus $z=k Bx$ is the orthogonal projection of $x$ onto the line of $Bx$, with $\|z\|^2=c$. We need a sharp upper estimate on $m$, the reciprocal squared overlap.

We have $\epsilon\le b\le c\le1$, $b^2\le r\le b$. Multiply the exponential tangent $\epsilon(1+q-s)\le\beta$ by $(1-\beta)$ and then, separately, by $(1-\beta)^2$. Taking expectations gives
$$
\epsilon\le b-r+(q+1)\epsilon b,\qquad
\epsilon\le b-r-f+2(q+1)\epsilon b.
$$
The identity $c-4l(b-lr)=r(k-2l)^2$ with $l=1$ yields $m\le e^q/4+q+1$.

A more accurate tangent is needed. For $(q+1)\epsilon\le1/16$ choose $l=1-(q+1)\epsilon$. Uniformly for $s\ge0$,
$$
\beta-l\beta^2\ge\epsilon(1-l\epsilon)+\epsilon(1-2l\epsilon)(q-s).
$$
For $\beta\le1/4$ use $\beta-\epsilon(1+q-s)\ge(\sqrt\beta-\sqrt\epsilon)^2$, by the exponential tangent at half the displacement. Here $l(\sqrt\beta+\sqrt\epsilon)^2\le1-2l\epsilon$. For $\beta\ge1/4$ the left side is at least $1-l$ by concavity in $\beta$ and the right side is at most $1-l$. Average and apply the square identity with this $l$. Inverting the bound $c\ge4\epsilon(1-(q+2)\epsilon)$ gives
$$
m\le e^q/4+(q+2)/4+(q+2)^2\epsilon/2. \tag{2}
$$

## Upper bound, second filter and the return amplitude

Put
$$
H=-\log(\|ABx\|/\sqrt r),\quad y=\|BAx\|/\sqrt r,\quad
D=\|(I-A)x-z\|^2 .
$$
The half log ratio is $H+\log y$. We will need the two inequalities
$$
Hc+2D\le p+5e^{-H}\quad(H\ge128),\qquad
y^2 r\le f+D+(k-1)^2r+2(k-1)e^{-H}. \tag{3}
$$

For the first, let $L(s)=s-2(1-e^{-s})^2$. It is nonnegative for $s\ge0$ since $L(0)=0$ and $L'=(1-2e^{-s})^2$. With $j=H-2+e^{-H}$ the scalar inequality
$$
\frac{j^2}{L(s)+e^{-H}}\le j+\frac{e^{2(H-s)}-1}{2}
$$
holds for all $s\ge0$. For $s\ge4$ replace the denominator by $j+s-H$. For $u=s-H\le1$ use $e^{-2u}\ge(1-u)^2$ and $j+u\ge2$. For $u\ge1$ positivity suffices. For $s<4$ use $2H^2\le e^{H-8}$.

Apply this inequality in the spectral calculus of $P$ to $z$, using $\|Az\|^2=e^{-2H}c$. Complete a square with $x$ and $z$, or apply $2ab\le a^2+b^2$ with the indicated reciprocal weights. This yields
$$
2jc\le \langle L(P)\rangle_x+e^{-H}+jc.
$$
Finally $D=\|(I-A)x\|^2-c+2\operatorname{Re}\langle x,Az\rangle$, with $\|Az\|\le e^{-H}$. This gives the first part of (3). For the second take $w=Bx$, $u=(I-A)x$ and use $0\le B^2\le B\le I$ to get
$$
\|w-Bu\|^2\le\|w\|^2-\langle w,Bw\rangle+\|u-w\|^2 .
$$
Expand $u-w=(u-z)+(k-1)w$ and use $|\langle Ax,w\rangle|\le e^{-H}\sqrt r$. The $2D$ term in the energy estimate will pay for the $D$ term in the numerator. Dropping both independently could lose a constant in the exponent.

## Optimization

Here are details to make the finite error in (1) reproducible. Since $\log y\le q$, we need consider only $H+E\ge Z/4$. Then $H\ge\max(128,4E)$, $v\le10^{-3}$ and $e^{-H}m\le v^2$. Consequently (3) gives
$$
H+2Dm\le pm+5v^2,\qquad Z/4-E-1\le pm.
$$
By the rough bound on $m$, $Z-pe^q\le4(E+2)^2$. Also $pe^q\le Z$ and
$(p-1)^2 Z\le(p+1)^2(Z-pe^q)$ by $e^{p-1}\ge(1+(p-1)/2)^2$. Thus $|p-1|\le6v$ and $1/2\le p\le2$. The same conclusion applies to the **actual** mean when the budget is the sum of means.

It follows that $\epsilon Z\le3$, $(E+2)^2\epsilon\le3v^2$ and $e^q/4-2(E+1)\le m$. Multiplying this last inequality by $4\epsilon c$ gives $c\le8\epsilon$ and $c-4\epsilon\le192v^2\epsilon$. In particular $\epsilon\le8r$. The two elementary moment inequalities and the square identity now give
$$
|k-2|\le48v,\qquad f\le768v^2 r,\qquad
y^2 r\le (1+200v)r+D.
$$
Use $(k^2-4)^2\le80v$ and the square $(4(y-1)-(k^2-4))^2\ge0$ to bound
$\log y\le y-1\le2Dm+410v$. Finally (2) bounds $pm\le M+2(E+2)v+3v^2$. Adding gives $H+\log y\le M+d$.

## Verification

* [LowTail](formal/LowTail.lean), [TiltLaw](formal/TiltLaw.lean), [TurnCost](formal/TurnCost.lean) prove the moment inequalities from a nonnegative scalar law.
* [TailWeight](formal/TailWeight.lean), [Suppression](formal/Suppression.lean), [SecondOrder](formal/SecondOrder.lean) prove (3) from spectral data and inner products. `MatrixLaw` uses the real entries of the two-vector spectral measure against the sum of its diagonal measures. Their almost-everywhere positivity and Fourier or spectral identifications are standard inputs.
* [LargeBudget](formal/LargeBudget.lean), [SplitEnergy](formal/SplitEnergy.lean), [TiltShape](formal/TiltShape.lean), [RareUpper](formal/RareUpper.lean) optimize the uniform bound.
* [RareBudget](formal/RareBudget.lean), [TwoModes](formal/TwoModes.lean), [RareLower](formal/RareLower.lean), [RareEnvelope](formal/RareEnvelope.lean) verify the finite example and that the ratio of the two bounds tends to one. Approximation in a fixed modular model is the written construction above.
