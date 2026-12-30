# When the observer has to wait for each reading

A reader who can dial any clock label, backtrack, and try again can distinguish two calibrated clocks using a surprisingly short record. What if the only way to get to the next label is to **wait**?

The worst-case advantage of feedback then disappears at the level of rates. With a common bandwidth bound, asking more and more questions in a fixed amount of time cannot even make the worst error grow to order one. These statements concern one uninterrupted record. A supply of new copies would be a different resource.

## 1. Two sharp laws

Use the pure-state assumptions and calibration of [RETURN-REUSE](RETURN-REUSE.md). The target has fixed finite reachable dimension and the calibrated probabilities have individual absolute errors at most $\varepsilon$. Consider future records of ordinary binary Lüders questions $P_{t_i}$. The extra return test is used **during calibration only**. The next date may depend on *all* preceding answers. On each branch require
$$
                         \sum_{i=2}^N |t_i-t_{i-1}|\le T .
$$
In particular this includes nondecreasing dates in any interval of width $T$. A run may begin immediately at the chosen origin by stationarity. Report total variation of the full answer law. Private common randomness and stopping are allowed, since one can condition on the random choices and pad a stopped record by repeating the last question.

| Rival promise | Upper bound for every fixed finite target | Matching example |
|---|---|---|
| No energy ceiling | $C\min(1,\varepsilon(N+T^2))$ | A weak fast line or two very close lines |
| Common fixed finite energy ceiling in absolute value | $C\min(1,\varepsilon(1+T)^2)$ | Two very close lines |

The upper bounds hold for $N\ge1,T\ge0$. For **one fixed target**, both bounds are attained up to constants for $N\ge2,T\ge4\pi$, with **fixed nondecreasing schedules**. This target has just two levels, energies $0,1$, is prepared on the ground ray and tests its equal superposition with the excited ray. The rivals need at most three levels and have a unique ground with all gaps from the ground at least $1/2$. In the second row a ceiling of two suffices for the example. The constants may depend on the target, calibration and common ceiling when imposed.

Both lower bounds persist even if calibration includes **all** experimental settings, outcomes, feedback and intermediate return tests to any fixed depth in a fixed bounded window. Both upper bounds permit arbitrary rival dimensions. Neither row assumes that one can tell from a finite record whether a device has a high energy level.

A contrast for this same target follows from [BOUNDED-READOUT](BOUNDED-READOUT.md). With three units of bandwidth, unlimited backtracking in a fixed sufficiently wide interval and full feedback, $N$ of order $\varepsilon^{-1/2}$ can suffice for a constant discrepancy. Spend the *same total interval* in order and **no number of questions** suffices as $\varepsilon\to0$. The operational meaning of a clock label therefore changes the inference one can draw from a record.

## 2. The geometric input

Use real spaces throughout, with a complex space regarded as real if needed. Let $A_t$ be the target translation and $U_t$ the rival translation. Write $P_t,Q_t$ for their questions. The calibration supplies a real isometry $W$ taking the reference input to the rival input. Put $\delta=C_0\sqrt\varepsilon$, increasing $C_0$ as necessary. At label zero and lags $|v|\le1$ we have
$$
 \begin{aligned}
     \|Q_0W-WP_0\|&\le\delta, &\quad \|W^*Q_0W-P_0\|&\le\delta^2,\\
     \|U_vW-W A_v\|&\le\delta, &\quad \|W^*U_vW-A_v\|&\le\delta^2.                      \tag{1}
 \end{aligned}
$$
See [the compression estimate](FORM-DRIFT.md) and [the identification proof](RETURN-REUSE.md#4-why-an-unseen-dimension-cannot-spoil-the-estimate). With a deterministic one-dimensional target use the stationary embedding. We need only (1) and finite speed of the reference projections,
$\|P_s-P_t\|\le B |s-t|$. All constants below are independent of the number of questions.

At any anchor $s$ use $W_s=U_s W A_{-s}$. For a question within distance one of $s$, (1) and the projection estimate in [FORM-DRIFT](FORM-DRIFT.md#3-translated-questions) give, for either answer, after adjusting $C_0$,
$$
             F_b=Q_b W_s-W_s P_b,\qquad
                 \|F_b\|\le\delta,\quad \|W_s^*F_b\|\le\delta^2 .                    \tag{2}
$$
Here $P_b,Q_b$ include the selected date. Moving the anchor by at most one costs
$$
       \|W_s-W_{s'}\|\le\delta,\qquad
       \|W_{s'}^*(W_s-W_{s'})\|\le\delta^2,                                          \tag{3}
$$
by substituting the lag in (1). Insert these changes as single-child nodes in the decision tree. They are changes of coordinates for the proof, with no operation performed on the clock. Begin with the first label as anchor, then move it one unit toward the next label whenever that label is more than one unit away. The initial state is matched at every anchor. The number $J$ of moves on a path is at most $\lfloor T\rfloor$ since each consumes one unit of variation since the preceding move. Equivalently keep the anchor one unit apart along successive pieces of the path as soon as they leave its unit neighborhood.

## 3. A potential for an adaptive tree

Write $y,x$ for the reference and actual unnormalized incoming vectors, $r=x-W_s y$, $Y=\|y\|$, $\rho=\|r\|$. At a binary node call the outcome agreeing with the preceding sign $S$ and the other $F$ (use either convention on the first step). The subscripts $S,F$ below denote outcomes. The letter $F_b$ still denotes the error operator in (2). Put
$$
    d=\begin{cases}1&\text{first step},\\
            \min(1,B|t_i-t_{i-1}|)&\text{otherwise}.\end{cases}
$$
The children have $y_b=P_b y$, $r_b=Q_b r+F_b y$. With $p_b=\|y_b\|/Y$ for $Y>0$, $p_S^2+p_F^2=1$ and $p_F\le d$ by the preceding projection. Quantities multiplied by $Y$ at a zero-reference node contribute zero, including all reference weights below it.

If $k$ questions remain, including this one, use
$$
             w=\sqrt{\rho^2+6k\delta^2Y^2},\qquad D=Yw .
$$
Define $w_b$ at the child with $k-1$ remaining. Write
$$
 u=p_S w_S+p_F w_F,\quad g=|p_S w_F-p_F w_S|,\quad b_0=\|Q_F r\|.
$$
In particular $w_S^2+w_F^2=u^2+g^2$ and $b_0\le w_F+\delta Y\le p_F u+g+\delta Y$.

**One-step estimate.** Orthogonality gives
$$
 \begin{split}
     u^2+g^2&\le w^2-4\delta^2Y^2+
                 2\delta Y(p_F\rho+b_0),\\
     u^2+g^2/2&\le w^2+2\delta Y d(w+u).                                            \tag{4}
 \end{split}
$$
For the first line the two squared errors from $F_b y$ cost $2\delta^2 Y^2$. In the cross term for a stay one can replace $F_S y$ by $Q_S W_s P_F y$ against $Q_S r$. Its norm is at most $\delta p_F Y$ by (2). Use $\delta Y$ for a flip. For the second line insert the estimate on $b_0$ and $2\delta Y g\le2\delta^2Y^2+g^2/2$.

Divide by $w+u$ and multiply by $Y$,
$$
                 \sum_b D_b+\frac{Y g^2}{2(w+u)}
                        \le D+2\delta dY^2 .                                       \tag{5}
$$
Take the fraction as zero at zero denominator. At an anchor change $D$ increases by at most $\delta Y^2$ by (3). Along a path the sum of the $d$'s is at most $H=1+BT$. The weights $Y^2$ are exactly the reference probabilities. Summation of (5) therefore gives, with $M=\delta(\sqrt{6N}+2H+J)$ and $J$ now a common upper bound on moves,
$$
 \begin{aligned}
    \sum_{a\text{ on a cut}}D_a&\le M,&
    \sum_{\rm questions}\frac{Yg^2}{2(w+u)}&\le M,&
    \sum_{\rm questions}Yg&\le2\sqrt N\,M.                                           \tag{6}
 \end{aligned}
$$
A cut can be any set of mutually incomparable nodes. Stop at it on paths that reach it. For the final inequality use Cauchy–Schwarz and $\sum Y(w+u)\le2NM$, grouping parents and children separately by question number.

A useful consequence is
$$
                 \sum_a d_aD_a\le HM .                                               \tag{7}
$$
Indeed assign each question the subinterval of $[0,H]$ of length $d_a$ starting at the sum of these lengths on its strict ancestors. Nodes covering any fixed interior parameter form a cut. Integrate its bound. The same argument works for any nonnegative node charges of bounded sum on each path, including a charge at a child equal to the $d$ of the next question after any intervening anchor changes. The bound is pathwise. Summing the worst lag at each depth instead could give a much larger number.


## 4. From the potential to total variation

Select any event in the answers. Propagate a second reference vector $z$ **backwards**, taking $z=y$ at selected leaves, zero at other leaves, $z=\sum_b P_b z_b$ at a question, and copying it across anchor changes. At every node $\|z\|\le Y$, by orthogonality and induction. Moreover,
$$
                   \|(I-P_b)z_b\|\le2d_b Y_b,                                      \tag{8}
$$
with $d_b$ the next question's lag charge on this branch, or zero at the end. For a terminal vector the claim follows directly. Otherwise resolve $z_b$ using the next sign. Its stay component lies within angle error $d_b$ of $P_b$, and the other component has norm at most $d_bY_b$ by the reference flip estimate. This argument allows that next date to depend on $b$.

Telescope the scalar $(W_s z,r)$ over the tree. Its initial value is zero. At a binary node the sum of its child values minus its parent value equals
$$
              \sum_b \big[(F_b z_b,r)+(W_s z_b,F_b y)\big].                           \tag{9}
$$
The second terms cost at most $\sqrt2\,\delta^2Y^2$ in total. For the first, split
$$
           F_b=-(I-Q_b)W_s P_b+Q_b W_s(I-P_b).
$$
Both off-diagonal maps have norm at most $\delta$ by (2). Using (8), the absolute contribution is at most
$$
          \delta Y(b_0+p_F\rho)
             +2\delta\sum_b d_b Y_b\,(\rho_b+\delta Y).
$$
Here $\|Q_b r\|\le\rho_b+\delta Y$. By (5), $u\le w+2\delta dY$, so the first term is at most
$\delta Yg+2\delta dD+3\delta^2Y^2$. Combining the bounds in (9), a convenient upper bound is
$$
             \delta Yg+2\delta dD+2\delta\sum_b d_bD_b+8\delta^2Y^2 .                  \tag{10}
$$
At a coordinate change the same difference costs at most $\delta D+\delta^2Y^2$ by (3). Sum (10) using (6)–(7) and $\sum_{\rm questions}Y^2=N$. The absolute value of the final sum on the selected leaves is at most
$$
                 \delta M(2\sqrt N+4H+J)+\delta^2(8N+J).
$$
Finally choose the event of leaves where the reference probability exceeds the rival's. The reference deficit on each is $-2(W_s y,r)-\rho^2$. Discarding the nonpositive term proves
$$
         \operatorname{TV}\le C\delta^2 [N+(H+J)^2]\le C'\varepsilon (N+T^2).
$$
No likelihood ratios of small path probabilities occur. In particular, a branch impossible in the target can have positive probability in the rival. Total variation is evaluated by the deficit on the other branches. This is the first upper bound.

## 5. With a common bandwidth, time pays for every error

Suppose $\|U_v-I\|,\|A_v-I\|\le B_1|v|$ with $B_1\ge1$. We can safely take $B_1$ larger than either fixed bandwidth. The following proof does not need a bound on the number of possible feedback decisions.

### Align the projection exactly

At zero abbreviate $Q_0=Q$, $P_0=P$. Set
$$
       V=QWP+(I-Q)W(I-P),\qquad \widetilde W=V(V^*V)^{-1/2}.
$$
The difference $V-W=(QW-WP)(2P-I)$ has norm at most $\delta$ and its compression by $W^*$ is $O(\delta^2)$. Thus $V^*V=I+O(\delta^2)$. For small $\delta$ the polar normalization exists, commutes on the right with $P$ because $QV=VP$, and changes $V$ by $O(\delta^2)$. In particular
$$
        Q\widetilde W=\widetilde W P,\quad
        \|\widetilde W-W\|=O(\delta),\quad \|W^*\widetilde W-I\|=O(\delta^2).
$$
The calibrated group estimates (1) still hold up to constants with $\widetilde W$ in place of $W$. For the compressed estimate expand both sides of $\widetilde W^*U_v\widetilde W-W^*U_v W$, using $U_{\pm v}W=W A_{\pm v}+O(\delta)$ in either cross term. The aligned isometry need not exactly send the preparation to the new preparation. Start with the old isometry and charge one change of coordinates. This is also why this argument does not automatically cover an arbitrary number of intermediate $G$ questions.

### Estimates proportional to a short lag

Write
$$
 D_v=U_v\widetilde W-\widetilde W A_v,\qquad
 E_v=\widetilde W^* U_v\widetilde W-A_v .
$$
For $|v|\le1$,
$$
                   \|D_v\|\le C\delta |v|,\qquad
                   \|E_v\|\le C\delta^2 |v|.                                        \tag{11}
$$
Here is an elementary proof. Work first with $0<|v|\le b=1/(8B_1)$. Then
$$
          D_{2v}=U_v D_v+D_v A_v,\qquad
          \|D_{2v}\|\ge(2-2B_1|v|)\|D_v\| .
$$
Double until the lag has magnitude between $b$ and $2b$. The product of factors $(1-B_1|2^j v|)$ along the way is at least $1-\sum_j B_1|2^j v|\ge3/4$. Dividing by the new lag and applying (1) proves the first inequality, with constants depending on $b$. For the second put $C_v=\widetilde W^* U_v\widetilde W$. The product defect satisfies $\|C_{2v}-C_v^2\|\le\|D_{-v}\|\|D_v\|$. Also $\|C_v-I\|\le B_1|v|$. Thus by the argument of [FORM-DRIFT, equation (3)](FORM-DRIFT.md#2-doubling-near-the-identity),
$$
        (2-2B_1|v|)\|E_v\|\le\|E_{2v}\|+C\delta^2 |v|^2 .
$$
Divide by $2|v|$ and iterate as before. The additive costs are bounded by a constant times $\delta^2\sum_j |2^j v|$, divided by the same lower product. This proves (11). The remaining interval $b\le |v|\le1$ follows directly from (1), and zero is exact.

### Use the moving copy at every date

Move to the isometry $U_t\widetilde W A_{-t}$ at each question, breaking longer moves into lags of size at most one. It intertwines the two answer projections perfectly. At a change of frame of cost $c=|v|$ the two errors of (3) are now at most $C\delta c$ and $C\delta^2 c$ by (11). The initial change costs $c=1$. Each path has total cost at most $1+T$.

At a question $\sum_b\|r_b\|^2=\|r\|^2$ and the telescoping scalar in (9) is unchanged. Use the potential $Y\rho$. Its sum does not increase under a question by Cauchy–Schwarz and increases by at most $C\delta cY^2$ under a move. Thus its sum over any cut is at most $C\delta(1+T)$. Each move costs at most $C\delta cY\rho+C\delta^2 cY^2$ in the scalar estimate. The integrated cut argument of (7) proves a final deficit at most $C'\delta^2(1+T)^2$ as claimed. This argument even allows infinitely many possible dates, provided the measured record has finite length. The bound is uniform in that length.


## 6. Matching physical examples

The close-line example in [REUSE-HORIZON, section 2](REUSE-HORIZON.md#2-a-small-line-splitting) needs only **two** questions for the $T^2$ term. Use dates $0,2\pi\lfloor T/(2\pi)\rfloor$, followed by repetitions. This gives $\Omega(\min(1,\varepsilon T^2))$ within the fixed bandwidth. If strictly increasing times are required, use arbitrarily small positive extra lags, shortening the second date slightly when necessary. Alternatively the score can ignore the remaining answers.

For the $N$ term, keep the preparation $g$ and let the excited vector in the rank-one question be
$$
                 x=\sqrt{1-\eta}\,e_1+\sqrt\eta\,e_\Omega ,
                 \qquad \eta=c\varepsilon,\quad 0<c\le1/4 .
$$
The excitation energies are $1,\Omega$ with $\Omega>1$. Compression of evolution to $g,x$ differs from the target evolution by at most $2\eta$ for **every** lag. Leakage has norm at most $2\sqrt\eta$. The projector at zero and $G$ preserve this plane, so the compressed questions have error $O(\eta)$ uniformly at all dates. The bounded-depth probability error is $O(\eta)$ even with $G$ and feedback. Choose $c$ small enough for the calibration.

Set $\tau=\pi/(\Omega-1)$ and ask at $0,\tau,\ldots,(N-1)\tau$. Conditional on the first yes, each further yes on the all-yes path has probability
$$
        \left|\frac{1+(1-2\eta)e^{i\tau}}2\right|^2
        =(1-\eta)^2-(1-2\eta)\sin^2(\tau/2)
$$
instead of $\cos^2(\tau/2)$. For every fixed $N,\varepsilon$ let $\Omega$ be large enough that $(N-1)\tau\le T$ and the all-yes probability difference is at least half its limit
$$
                   \tfrac12[1-(1-\eta)^{2(N-1)}] .
$$
That limit is bounded below by a constant times $\min(1,N\varepsilon)$. Taking the better example proves the first lower bound, since a maximum is at least half a sum. The frequency can be finite in every experiment.

**A mean-energy bound on the first excitation does not remove this obstruction.** Use only $m=\min(N,\lceil1/\eta\rceil)$ of the questions in the score. Choose $\tau$ a sufficiently small fixed multiple of $\eta$ and fill in the energy $\Omega=1+\pi/\tau$. The occupied mean on $x$ is $1+\pi\eta/\tau$, a fixed constant. The schedule length is bounded by the chosen multiple of $\eta(m-1)$. The reference loss on the all-yes path is $O(m\eta^2)$ and the rival loss is bounded below by a fixed positive multiple of $(m-1)\eta$. This suffices for the $N$ lower bound. Energy **after rare outcomes** can be much higher. A bound on energy in every accessible state would be a stronger promise.

## 7. Relationship to earlier work

[Gao's quantum union bounds](https://arxiv.org/abs/1410.5688) and [O'Donnell and Venkateswaran](https://arxiv.org/abs/2103.07827) control success and disturbance under sequential projections. [Generalizations of the Zeno effect](https://arxiv.org/abs/1901.09393) and [Zeno phases](https://arxiv.org/abs/1305.6433) analyze dynamics under frequent interventions. [Energy-constrained channel discrimination](https://arxiv.org/abs/2006.06659) relates energy restrictions to continuity and distinguishability. The experimental access and risk being bounded matter, including whether [post-measurement states are available](https://arxiv.org/abs/2602.12258).

The candidate advance here is the pathwise variation law for **all events** of a single adaptive measurement tree, including frequent **unsuccessful** answers and possible deviations from the advertised model. In particular (5) uses the difference between the two distributions of branch norms, and (8) uses the next question on that particular branch. Controlling just one survival string would leave these issues open. These comparisons do not establish priority.

The experiment assumes a stationary unitary group, a trusted update rule, a calibrated time labelling and an order of interventions. It shows how charging for motion through those labels changes what an observer can learn. It does not derive the temporal order of the laboratory operations.

