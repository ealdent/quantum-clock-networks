# A direct energy inequality for three dates

The [precision threshold](ZOOM.md) allows every nonnegative spectrum of finite mean as a rival. Here is a finite-spacing inequality for any one of them. It does not require a Taylor expansion, a spectral cutoff or additional measurements beyond the two complex amplitudes. An unknown linear phase must be accounted for when only phase-invariant tests are supplied.

For $h>0$ put $\theta=hY$, $z=\mathbb E e^{i\theta}$, $w=\mathbb E e^{2i\theta}$ and $m=\mathbb E Y$. For any real $b$ let
$$
 U=2-2\cos\theta,\qquad W=U-2b\sin\theta+b^2.
$$
Write $A=\mathbb E U^2$, $P_b=-\mathbb E[\sin\theta\,W]$ and $Q_b=\mathbb E W^2$. Then
$$
 \boxed{2\pi(P_b)_+^4\le(hm-\operatorname{Im} z)\,A\,Q_b^2.}\tag{1}
$$
Every quantity other than the desired energy is determined by the two amplitudes. With $z=x+iy$, $w=p+iq$,
$$
 \begin{aligned}
 A&=6-8x+2p,\\
 P_b&=b+(-2-b^2)y-bp+q,\\
 Q_b&=A-4b(2y-q)+2b^2(3-2x-p)-4b^3 y+b^4 .
 \end{aligned}
$$
[Lean proof including the formulas](ModularTime/Plate.lean). In particular, if $A Q_b>0$ one may add $2\pi(P_b)_+^4/(A Q_b^2)$ to the usual linear lower bound $\operatorname{Im}z$ on $hm$. For unknown amplitude phases, minimize the resulting bound over all phases consistent with the actual measurements and admissibility. Testing one favorable phase choice would not suffice.

## Proof

For $t\ge0$ let $n(t)=(-\sin t)_+$ and $u(t)=2-2\cos t$. We have
$$
 2\pi n(t)^2 \le (t-\sin t) u(t).
$$
Indeed the only case needing care is $\pi\le t\le2\pi$. Set $x=2\pi-t$. On $[0,\pi]$,
$x-\sin x\le x(1-\cos x)\le\pi(1-\cos x)$ by integrating $1-\cos x$. Hence $t-\sin t\ge\pi(1+\cos t)$, sufficient by the sine-square identity. This last lower bound also holds for $t\ge2\pi$ when the sine is negative. [Pointwise Lean proof](ModularTime/NegativeSine.lean)

Also $n^2\le U$ and $W\ge0$, since $U\ge\sin^2\theta$. Thus $(P_b)_+\le\mathbb E[nW]$. Cauchy–Schwarz followed by a second application gives
$$
 (P_b)_+^4\le (\mathbb E n^2)^2(\mathbb E W^2)^2
 \le \frac{\mathbb E(\theta-\sin\theta)}{2\pi}\mathbb E U^2\,(\mathbb E W^2)^2 .
$$
For the second application use $n^4\le(\theta-\sin\theta)U^2/(2\pi)$. Expanding the three integrals gives the displayed formulas. [Lean integral argument](ModularTime/PriceExpectation.lean)

## Why this bound is sensitive to the right scale

Use the notation of [the short-window theorem](ZOOM.md) at $N=2$. If the test error is $\delta\sim\tau h^{11/3}$ and costs stay bounded, align the amplitudes so $c_h\to c$ along a subsequence. Let $s=c-\mu$ and $b=h\beta$ for a fixed real $\beta$. For a *backward* rival, $z,w$ in (1) are those of $Y$, while the moments aligned to the reference are those of $Z=c_h-Y$. The signs matter. Expanding the first two frequencies, or using the test $P_h$ of [section 3](ZOOM.md#3-lower-bound-in-the-threshold-theorem), gives
$$
 \frac{\operatorname{Im}z}{h}\to s,\qquad
 \frac{P_{h\beta}}{h^3}\to\mathbb E[(X-c)(X-c+\beta)^2].
$$
The latter expression is the monic polynomial test with the constant term free. By the fourth-moment calculation in that section, $A/h^{11/3}$ has upper limit at most $C\tau$. Replacing $Z$ by $Y$ here only rotates by $hc_h$ and conjugates the moments. On the reference this keeps the fourth-order term $O(h^4)$ and on the errors it changes the scaled real parts by $o(1)$. Also $Q_{h\beta}=A+O(h^4)$, by the two-frequency expansion of the other terms in $Q$. Divide (1) by $h^{12}$. Maximizing over $\beta$ recovers the lower bound in [the three-date formula](ZOOM.md#1-a-testable-case). A nonpositive $s$ is excluded for positive variance by making the polynomial test arbitrarily large. The general construction there shows that the constant $2\pi$ in (1) cannot be increased uniformly.

For a fourth available date it is useful to weight the law by $\chi=(1+\cos\theta)/2$ and apply the proof to this subprobability. The proof is homogeneous in the measure. The first factor becomes $\mathbb E[\chi(\theta-\sin\theta)]\le hm-\operatorname{Im} z$ and the other factors involve at most frequency three. This suppresses an alias at angle $\pi$ that matters at the full four-date optimum.

## Verification and the four-date distinction

[Lean](ModularTime/ShortConstants.lean) checks all six design constants for $N=2,3$, including the constraints on the residual moment measure. At $N=3$, $k=2$, write the three real errors as $(x,y,z)$. The mass and first cosine moment in (3) of [the threshold theorem](ZOOM.md) are
$$
 a=-8x+2y,\qquad d=7x-4y+z.
$$
Thus $b\ge0$ is an allowed atom at zero if $|d-b|\le a-b$. The full optimum is $b=7/8$, $a=1$, $d=3/4$. Forbidding all mass except the atom at zero would incorrectly give only $13/15$.

| Number of dates | $k$ | Minimal design | All comparisons |
|---|---:|---:|---:|
| 3 | 2 | 7 | 5 |
| 4 | 2 | $8/9$ | $7/8$ |
| 4 | 3 | 124 | 22 |

[The high-precision check](verification/zoom.py) constructs rivals with positive probabilities on actual energy levels. For the full four-date $k=2$ example at the unit budget boundary, using only (1) approaches $0.92253964\ldots$. The weighted version approaches one. The script tests both predictions. At three dates with $h=10^{-18}$ it exhibits mean cost $0.9965150813\ldots$ with error below $1.01$ times the predicted threshold for each design. The bound on that particular competitor from (1) is $0.9965144149\ldots$. These are high-precision numerical examples. The asymptotic conclusions rely on the proofs.

The [scalar minimization](ModularTime/PriceCurve.lean) and [decimal enclosures](ModularTime/Cutoff.lean) are Lean checked. The use of (1) to take the limit, and the four-date weighting interpretation, are written arguments.
