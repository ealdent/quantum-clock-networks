# One clock, observer, target and independent archive

**One connected pair-interaction law supports a strict order of fit, a writable physical command, different target states at opposite internal settings, and a stable independent report of the setting and actuator polarity.** Every spin is individually unbiased and the whole state has full rank. A cut removes the report. Yet reversing which sign is called the cause gives the same contrast. The setting is conserved, and the comparison has no internal trigger.

This combines the [clock ranking](README.md) with a variant of the [five-spin observer](../witness/README.md). It does not assume the ground-space formulas for the isolated five spins survive additional couplings.

## 1. A single stationary specification

Use the two-spin clock $C,B$ and the test cells $0,\ldots,n+1$ of the history construction. Write $1,\ldots,5$ for **different** spins forming the observer and its environment. Site 1 is writable memory, 2 a relay, 3 the physical command, 4 the target, 5 the independent witness. Add a setting sign $Z_T$ at the command and an archive sign $Z_F$ at the witness. Neither the setting nor the command couples directly to the archive.

The state is proportional to $\exp(-H)$ with the following dimensionless energy, where $H_{\rm cells}$ is the negative sum of the two commuting cell couplings in [the main construction](README.md).

$$
\begin{aligned}
H={}&-a(K_x+K_z)-bZ_C Z_1\\
&-\sum_{i=1}^4 (J_i Z_i Z_{i+1}+k_i X_i X_{i+1})
-g Z_T Z_3-c Z_5 Z_F\\
&+H_{\rm cells}+V,\\
V={}&-\epsilon\left(Z_3 Z_{M_0}+
\sum_{i=0}^n Z_{M_i} Z_{M_{i+1}}\right).
\end{aligned}
\tag{9}
$$

All strengths are positive except the possible actuator reversal $J_3=f|J_3|$, $f=\pm1$. One may combine the two polarities in a single law by making $f$ the value of an additional sign, in which case this one interaction has three factors. For $\epsilon>0$ the interaction graph is connected. Its links are undirected. The setting $T$ and archive $F$ have only sign couplings and commute with the law. Each of the five intervening spins has noncommuting couplings. In particular no nonconstant operator on site 1 alone, nor on site 3 alone, commutes with the law. This is the sense of “writable” here. It does not constitute a write protocol.

There is no clock-conditioned sample selection for the target contrast. Compare the two complete equilibrium sectors of the internal setting. The product of $X$ on every spin is a symmetry and makes all individual $Z$ signs fair. For any two distinct such signs $Z_i,Z_j$,

$$
\Pr(Z_j=+1\mid Z_i=+1)-\Pr(Z_j=+1\mid Z_i=-1)=\langle Z_i Z_j\rangle .
\tag{10}
$$

For conserved $Z_i$ the two conditional subensembles are stationary under exactly the same law. Equation (10) is also symmetric in $i,j$. In particular the setting and archive have equal power to predict one another. Their correlation alone cannot say that the setting originated the command. The symmetry giving unbiased **$Z$ signs** does not in general force every one-spin density matrix to be maximally mixed. Here the other means also vanish. In the product $X$ basis all off-diagonal terms flip pairs, so a lone $Z$ or $Y$ cannot contribute to the trace. A product of $Z$ on all spins commutes with every term and reverses a lone $X$ or $Y$.

## 2. Strict evidence for a path, at any finite positive strengths

For $f=+1$ every pair of signs joined by a path of $ZZ$ couplings has strictly positive correlation. To prove it, work in the product $X$ basis. The $XX$ terms are diagonal. Let $L$ be the sum of absolute strengths of all terms, and put $A=LI-H$. Every matrix entry of $A$ is nonnegative. In the expansion of $\exp(A)$, the product of all $ZZ$ links on a simple path flips just its endpoints. All permutations of these selected terms give the same product, canceling the factorial denominator. More explicitly, group the terms as a nonnegative diagonal matrix and positive multiples of permutation matrices. All other contributions are nonnegative. For endpoints $i,j$ and path $\mathcal P$ this proves

$$
\langle Z_i Z_j\rangle\ge e^{-2L}\prod_{e\in\mathcal P} J_e>0,
$$

where $J_e$ here denotes the corresponding positive $ZZ$ strength. The denominator uses $\operatorname{tr} e^{-H}\le (\dim\mathcal H)e^L$. The rough bound is for strictness, not a practical estimate.

Changing the actuator polarity conjugates the state by $X_4X_5X_F$. This reverses every sign correlation from the observer side to the target side, leaving the entire observer marginal and all history scores unchanged. The parity of $Z_1$ and $Z_F$ therefore guesses the polarity with accuracy $(1+|\langle Z_1Z_F\rangle|)/2$. It does not read the polarity wire. The stable sign $Z_F$ by itself predicts $Z_T$ at known polarity. If the $ZZ$ actuator bond alone is deleted, flipping all right-side signs is a symmetry, even if $X_3X_4$ remains. Every crossing sign contrast is then zero. Cutting all interactions between command and target also gives zero. This is a calibrated test of a path in (9). An arbitrary hidden coupling is not excluded.

## 3. Order at finite temperature

First put $\epsilon=0$. Everything except the clock is allowed as the reader in [the general theorem](Reader.md). The sole clock contact is through $Z_C$. The unbiased conserved sign $Z_F$ has nonzero correlation with the clock by Section 2. Thus $z=\langle K_z\rangle>x=\langle K_x\rangle$, and the unique preferred list exists for every $n$. This argument requires no assumption about which end of the five-spin wire should be called input. Interchanging the axis used for the **clock contact** alone reverses the score preference. Flipping the **actuator polarity** alone leaves it unchanged.

A useful bound avoids numerical inversion of the reader theorem. For $d=|\langle Z_C Z_F\rangle|$,

$$
z-x\ge\frac{z(1-z^2)d^2}{3+(1-z^2)d^2}.
$$

In fact the positive series for the radial logarithm in (8) implies $\operatorname{artanh}x+xd^2/3\le a$. The tangent inequality at $z$ gives $(a-\operatorname{artanh}x)(1-z^2)\le z-x$. Eliminate $x$ from the right-hand lower bound.

For the unperturbed path let $\lambda=uv$, $s=((1+\lambda)/2)^n$. The full-list lead and neighboring pair gap satisfy

$$
\Gamma\ge \frac{z-x}{2}\,s\,[1-(1+\lambda)^{-2}],\qquad
\gamma=(z-x)\lambda(2+\lambda)/8.
$$

Now turn to the **single connected law** with $\epsilon>0$. Put $v_0=(n+2)\epsilon\ge\|V\|$. For the two equilibrium states at zero and nonzero contact the trace distance $t$ is at most $v_0/2$. Indeed the sum of their relative entropies is the trace of their difference times $V$ up to sign, hence at most $2tv_0$. It is at least $4t^2$. For the lower bound project onto the positive part of the density difference, apply relative-entropy monotonicity, and use the binary divergence bound $D(p\Vert q)\ge2(p-q)^2$ in natural units. This last inequality follows from the second derivative $1/[p(1-p)]\ge4$ at fixed $q$ and the zero minimum at $p=q$.

Every score (1) is an effect expectation. A difference of scores can therefore change by at most $v_0$. Taking $v_0<\min(\Gamma,\gamma/2)$ preserves the unique global winner and also separates the adjacent gaps from any spurious nonneighbor gaps by a threshold. Every sign correlation changes by at most $v_0$ too. The equilibrium conditional on either value of $T$ gives the same history scores as the mixture, because global reversal flips all event and report signs together and permutes the summed outcomes. None of these arguments needs an intervention at a clock time.

## 4. Certified example

Take $a=1$, $b=c=g=|J_i|=3/2$, $k_i=1/4$, $u=v=4/5$ and $f=+1$. [check_bridge.py](check_bridge.py) evaluates the finite clock and observer at $\epsilon=0$. It factors off the $K_z$ block and uses the remaining effective clock sign as a two-level system. The two conserved signs label blocks. Global reversal reduces the four blocks to two real matrices of size 64. Integer matrix recurrences evaluate the exponential through degree 83, with a geometric bound on the remaining Taylor tail using operator norm at most $50/4$. The displayed numbers are rounded from enclosing rational intervals of width $10^{-8}$.

| Quantity | Unconnected cells, $\epsilon=0$ |
|---|---:|
| Setting contrast on physical command | 0.899732 |
| Setting contrast on target | 0.810707 |
| Archive guesses setting | 83.2695% |
| Archive guesses clock sign | 73.6071% |
| Writable memory and archive guess actuator polarity | 79.9332% |
| Clock correlations $z,x$ | 0.761594, 0.527187 |
| Pair gap | 0.049507 |

For **twelve ranked cells** the certified lead over every other list is greater than 0.002 before connecting them. Set $\epsilon=1/14000$. Then $v_0=0.001$. The connected law has a lead above 0.001 and a neighboring gap above 0.0485. Its target contrast exceeds 80.97 percentage points and its archive guesses the setting with accuracy above 83.21%. These are bounds for this example, not fitted data. The margin granted to the connecting terms shrinks with length in this proof. We have not proved a nonvanishing all-list margin in the infinite-size limit.

## 5. Why this still falls short

The evidence here goes beyond a rearranged conditional sample. At fixed internal setting the target's entire reduced state differs. A physically separate archive carries a report and never interacts directly with the setting. A known cut destroys its predictive power. A coherent input–output control task or a controllable change **of** the setting is a stronger requirement. $Z_T$ and $Z_F$ are fixed signs in each sector and are both conserved. Neither initiates anything under (9).

There is also a clean disproof of an overly strong reading of the score. The preferred order remains at $\epsilon=0$ even though all transmission between the test cells is gone. The clock part and the observer then have genuine interactions, but the scored path is a property of how the questions compare those cells. This construction uses no blank memory. It does supply a state-selection rule, a path geometry, a choice of sign basis and the interaction architecture. The two equal-prior hypotheses “the setting selected the archive” and “the archive selected the setting” cannot be separated by (10).

[Bridge.lean](Bridge.lean) checks the explicit reader bound given the series and tangent estimates, the trace-distance reduction, score stability, a nonnegative product bound and the symmetric conditional identity. The Hamiltonian reduction, perturbation proof and sign symmetries are written arguments. The exact matrix intervals are computed independently by the script.
