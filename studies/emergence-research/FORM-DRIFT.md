# Why one fixed delay improves the error power

Suppose a small model predicts rotations, and we have identified a copy of its vector space inside a larger device. A random delay test shows that this copy moves with vector error $O(\sqrt\varepsilon)$. For a probability forecast, the component *inside* the copy matters to first order. An extra fixed delay improves that part of the error to $O(\varepsilon)$.

## 1. Compression of a group

Let $T_t$ be a norm-continuous orthogonal or unitary group in $V$, $U_t$ a strongly continuous group of the same kind in any Hilbert space and $W:V\to H$ an isometry. Write $C_t=W^*U_t W$. Choose a fixed small $h>0$ with $\|T_t-I\|\le1/8$ on $[0,h]$, and put $l(t)=1+|t|/h$. Suppose
$$
 \begin{split}
       \|U_t W-W T_t\| &\le a l(t), \qquad 0\le a\le1/8,\\
               \|C_h-T_h\|&\le e .
 \end{split}                                                                         \tag{1}
$$
For a finite-dimensional reference the condition on $T_t$ follows from strong continuity, with no restriction on phase multiplicities. The first line of (1) follows with $a=O(\sqrt{\varepsilon})$ from the randomized test in [RETURN-REUSE](RETURN-REUSE.md#3-the-measured-probabilities) at sufficiently small errors. The second is a single fixed delay, with $e=O(\varepsilon)$ from the extra measurements at that delay. The first line supplies coarse phase information. A bound only on leakage out of $WV$ would allow additional whole turns inside that space.

**Theorem.** Uniformly over such groups and isometries,
$$
                     \|C_t-T_t\|\le (32a^2+2e)\,l(t)^2.                              \tag{2}
$$
In particular the compression error is linear in $\varepsilon$ on every fixed bounded interval. The proof uses neither diagonalization nor a frequency gap.

## 2. Doubling near the identity

Write $E_t=C_t-T_t$, $D=WW^*$. The exact multiplication error is
$$
               C_{s+t}-C_s C_t=W^*U_s(I-D)U_t W .
$$
Its norm is at most $a^2 l(s)l(t)$ using (1) at $-s,t$. The weaker bound $2 a^2 l(s)l(t)$ works even with two contractive maps that multiply to the identity in place of $W^*,W$, provided both corresponding intertwining bounds are supplied. Indeed subtract $T_sW^*$ on the left, and on the right bound $\|I-D\|\le2$ and subtract $WT_t$. Use this latter estimate to cover both cases.

For $0\le s\le h$ the bounds in (1) give
$\|C_s-I\|+\|T_s-I\|\le 1/2$. For operators $X,Y$ satisfying that condition,
$$
         \tfrac32\|X-Y\|\le\|X^2-Y^2\|.                                              \tag{3}
$$
Subtract $2(X-Y)$ from $X^2-Y^2$ to obtain $(X-I)(X-Y)+(X-Y)(Y-I)$. This is why the argument also works when rotations do not commute with their errors.

Let $M=\sup_{0\le s\le h}\|E_s\|$. For $2s\le h$, $\|E_{2s}\|\le M$. For $h\le2s\le2h$ split $2s=(2s-h)+h$. Contractivity, the product error and (1) give $\|E_{2s}\|\le M+8a^2+e$. Apply (3) and the product bound once more to obtain
$$
        \tfrac32\|E_s\|\le M+16a^2+e,\qquad M\le32a^2+2e.                            \tag{4}
$$
For $t\ge0$ take $n=\lfloor t/h\rfloor+1$, $s=t/n$. Putting $B=32a^2+2e$, each step from $js$ to $(j+1)s$ adds at most $B+4(1+j)a^2$ to the norm of the error, by the same product and contraction arguments. Thus $\|E_{ns}\|\le n^2 B$ by induction starting at $j=1$. Since $n\le l(t)$ this proves (2). Taking adjoints covers negative $t$.

## 3. Translated questions

Suppose $P,Q$ are projections on $V,H$ with $\|W^*QW-P\|\le f$. Then $\|QW-WP\|\le\sqrt f$. Indeed, for $F=W^*QW-P$,
$$
   \|(QW-WP)x\|^2=\langle (I-P)x,F(I-P)x\rangle-\langle Px,FPx\rangle .
$$
This follows by separating the two output components using $Q$ and $I-Q$, then using the isometry and projection equations. The two input components have squared norms summing to $\|x\|^2$. More generally a pair of contractions with forward and backward intertwining errors at most $a_1$ and compression error $e_1$, followed by a pair with errors $a_2,e_2$, gives errors at most $a_1+a_2,e_1+e_2+2a_1a_2$. Use the same product expansion as in section 2. Apply this twice to $Q_t=U_t Q U_{-t}$, $P_t=T_t P T_{-t}$ to get
$$
         \|W^*Q_tW-P_t\|\le 2(32a^2+2e)l(t)^2+f+4a l(t)\sqrt f+2a^2 l(t)^2 .       \tag{5}
$$
A vector error of order $\sqrt{\varepsilon}$ thus suffices once the calibrated compressions are accurate to order $\varepsilon$ at the origin and at one delay. The same conclusion holds for complementary answers.

**Sharp time dependence.** A one-dimensional reference with $T_t=1$ can be embedded on the equal superposition of two levels with phases $e^{\pm i\theta t}$. Its compression is $\cos(\theta t)$ and leakage norm $|\sin(\theta t)|$. Equation (1) holds with $a=h|\theta|$, $e=h^2\theta^2/2$ for small $\theta$. The quadratic growth in (2) is necessary until $|t|$ reaches order $1/|\theta|$. A ground-state version observable in a sequence of measurements is in [REUSE-HORIZON](REUSE-HORIZON.md).

No norm estimate on the derivative of $U_t$ at zero follows.


## 4. Formal statement

[DriftTheorem.all_dates](ModularTime/DriftTheorem.lean) proves (5) in Lean on real Hilbert spaces directly from the two measured compression bounds and
$$
  4\int_{-h}^h\|U_tW-WT_t\|^2\,dt\le h a^2 .
$$
A complex space can be viewed as real here. The theorem assumes contractive groups with adjoints given by time reversal, isometric embedding and its adjoint, continuity of the scalar displacement, the small angle bound, $h>0$ and $0\le a\le1/8$. It uses [DriftClock](ModularTime/DriftClock.lean) for the interval estimate, [DriftAll](ModularTime/DriftAll.lean) for the quadratic law, and [DriftLuders](ModularTime/DriftLuders.lean) for the sharp projection inequality. Deriving the integral on this particular embedding from the laboratory statistic in [RETURN-REUSE](RETURN-REUSE.md), including polar normalization, is a separate written argument.

