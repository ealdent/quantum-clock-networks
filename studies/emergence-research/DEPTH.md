# How many interventions can establish that four questions do not belong to one clock?

**Candidate theorem.** In the experiment below, doubling the energy–duration budget can multiply the cost of a short-trial test by about $2^8$ in scaling terms. Longer records lower the exponent to four. A new independent preparation is allowed after any intervention. The cost counts **every** binary intervention, including all failed attempts.

Let $B$ be the maximum number of cycles allowed across the observation window and let $L\ge2$ be the most questions allowed on a single preparation. To distinguish the specified static source from **any** single-clock competitor in the class below, with each error probability at most $1/3$, the least worst-case number of interventions is
$$
          \boxed{\displaystyle N(B,L)=\Theta(B^4 + 4^{-L} B^8).}       \tag{1}
$$
The constants are independent of both $B$ and $L$ for sufficiently large $B$. With one question per preparation the task is impossible. At fixed $L\ge2$ the exponent is eight. At $L\ge 2\log_2 B+O(1)$ the cost is already of order $B^4$. The coefficient of $\log B$ depends on the choice of labels in this example. Feedback, randomization, selective restarts and varying the labels after seeing earlier answers are allowed on the lower-bound side.

The key resource is the ability to ask **the same** question again on the updated state. If physical labels must occur only once in chronological order the protocol does not apply. This is an experiment with repeatable interventions and hidden clock labels.

## 1. Precisely which alternatives?

All questions are rank-one yes projections $P_i$ with the Lüders update, the input $g$ is pure, and the initial yes probability at every label is $1/2$. For each question use the phased vector $\psi_i=\sqrt2\,P_i g=(g+x_i)/\sqrt2$. Then $x_i$ is unit and orthogonal to $g$. Inner products below are conjugate-linear in the first argument. Use four labels $o,a,b,d$.

**Static source.** Take orthonormal $g,e,z$ over the complex numbers. With $\alpha=\sqrt2-1$, $t=\alpha/3$, $\zeta(x)=\exp(2\pi i x)$, use
$$
           x_o=e,\quad x_a=\zeta(1/3)e,\quad
           x_b=\zeta(t)e,\quad x_d=z .                            \tag{2}
$$
The angle between the first two phases is $120^\circ$. This makes the minimum $|\langle\psi_i,\psi_j\rangle|$ exactly $1/2$ over distinct pairs, attained on $oa$ and on pairs involving $d$. No pair has parallel yes vectors.

**Clock.** Unknown dates $t_i$ and one strongly continuous unitary group, fixing $g$, translate one projection to all four labels. Write $f$ for spectral frequency in turns per unit of time. With respect to $x_o$ assume
$$
                   |f|\,\max_{ij}|t_i-t_j|\le B\quad\text{a.s.}
$$
No dimension bound, spectral multiplicity, energy spacing, sign or lower gap is assumed. The lower-bound competitor even has a simple ground and four dimensions. For a stationary $g$ at nonzero energy, first subtract that energy. The unknown device and its dates are fixed across all trials. Testers have only the four labels, preparations, classical coins and answers. They cannot prepare their own input states or implement controlled versions of the questions.

The alternative $\text{static}$ in (1) is a **single calibrated example**, versus an entire family of clocks. A minimax rate over all non-clock devices arbitrarily close to clocks would have no such finite bound.

## 2. What any bounded clock must get wrong

Use real correlations $C_{ij}=\operatorname{Re}\langle x_i,x_j\rangle=1-2d_{ij}$ obtained from disagreements. Define $a_0=1/3$ and
$$
        R=\frac{\sin(2\pi(a_0-t))}{\sin(2\pi a_0)},\quad
        S=\frac{\sin(2\pi t)}{\sin(2\pi a_0)},\qquad
        D=\|x_b-Rx_o-Sx_a\|^2 .
$$
Thus $R,S>0$ and (2) has $D=0$. If $|C_{od}|,|C_{ad}|\le1/8$, **every clock** satisfies
$$
                             D\ge c_* B^{-4}                     \tag{3}
$$
for a positive constant $c_*$. This is the $120^\circ$ version of the [quarter-turn arithmetic bound](WINDINGS.md), with the following proof to make the change of angle explicit.

Let $u,v,d'$ be the clock dates of $a,b,d$ relative to $o$. At frequency $f$ put $r_f=|\zeta(fv)-R-S\zeta(fu)|$. Then $\int r_f^2=D$. If $r_f\le h$, subtracting squared moduli gives
$|\cos(2\pi fu)-\cos(2\pi/3)|\le (1+R+S)h/(2RS)$.
Choose the sign of $f$ so the sine of $2\pi fu$ is nonnegative. Its difference from $\sin(2\pi/3)$ is $O(h)$ by factoring the difference of squares and using the nonzero target sine. Thus for a fixed $K$ there are integers $i,j$ with
$$
       |fu-i-1/3|,\ |fv-j-t|\le Kh .
$$
For two such signed points $f,g$ with lifts $i,j$ and $m,n$, expanding the determinant as in [WINDINGS](WINDINGS.md#3-lower-bound-for-any-spectrum) gives
$$
 |(i-m)\alpha-(3mj+j-3in-n)|\le18KBh,\qquad |i-m|\le3B
$$
when $B\ge1$ and $Kh$ is small. The nonzero integer case has left side at least $1/(10B)$ by the conjugate argument for $\sqrt2$. Take $h=c_0 B^{-2}$ with a sufficiently small fixed $c_0$. Then $i=m$, so
$|(f-g)d'|,|(f-g)(d'-u)|\le 8KBh$ using $|fu|\ge1/4$.
All such points agree on both real correlations with $d$ to within $1/16$. At least one of these two correlations at a point has magnitude at least $2/5$ for small $c_0$. Indeed the sum of the two squared projections of a planar unit vector on directions with inner product $w$ is at least $1-|w|$, here close to $1/2$. If at least $15/16$ of the mass were good, one of the two mean correlations would exceed $1/8$ in magnitude, even allowing arbitrary contributions from the other $1/16$. Markov gives (3), with $c_*=c_0^2/16$.

The first three real correlations determine $D$ linearly. Thus two-test trials already give an $O(B^8)$ protocol by estimating a constant number of Bernoulli means to $O(B^{-4})$. The following protocol uses more of the geometry.

## 3. The event that exposes a missing direction

Let $W$ be the complex span of $\psi_o,\psi_a$. Put
$$
  s_g=\|(I-\Pi_W)g\|^2,\qquad s_b=\|(I-\Pi_W)\psi_b\|^2,
  \qquad \lambda=|\langle\psi_o,\psi_a\rangle|^2 .
$$
For the source $(s_g,s_b,\lambda)=(0,0,1/4)$. For $\lambda<1$ and a unit start $h$, let $A_m(h)$ be the probability of **all no** when alternating $o,a,o,a,\ldots$ for $m\ge1$ steps. Then
$$
 A_m(h)=s_h+(A_1(h)-s_h)\lambda^{m-1},\quad
                 s_h=\|(I-\Pi_W)h\|^2 .                          \tag{4}
$$
The part orthogonal to both questions passes every time. Inside $W$ a no projects onto a line, and switching lines keeps a fraction $\lambda$ of the squared norm. This elementary case of alternating projections is related to [convergence of alternating projections](https://www.sciencedirect.com/science/article/pii/S0022247X97952021) and to [undetected subspaces in repeated quantum detection](https://arxiv.org/abs/1909.02114). To use $h=\psi_b$ first ask $b$ and keep the yes branch, whose probability is exactly $1/2$. Use the **joint** probability, with no free conditioning.

Let $e_0$ be the largest error of the three real triangle correlations from their values in (2). Near the source,
$$
                     D\le C(s_g+s_b+e_0^2).                       \tag{5}
$$
For a proof, put $U=W\cap g^\perp$. For small $s_g$ this is one complex line since the projection of $g$ onto $W$ is nonzero. The components of the three $x_i$ outside $W$ have norm at most $\sqrt{s_g}+\sqrt{2s_b}$. Their components along $\Pi_Wg/\|\Pi_Wg\|$ have magnitude at most $\sqrt{s_g/(1-s_g)}$ by orthogonality to $g$. Hence squared distances to $U$ are $O(s_g+s_b)$. Projecting into $U$ perturbs each real inner product by at most that order. In this real two-plane the projected $x_o,x_a$ form a well-conditioned basis because their limiting Gram determinant is $3/4$. The two inner products of the projected residual with this basis are $O(e_0+s_g+s_b)$, since both vanish in (2). Bound its squared norm using the inverse Gram matrix and add the squared distance of the residual outside $U$. This proves (5). The rank-one promise enters here and in (4).

Consequently a clock must differ by a fixed amount on one of the two comparisons with $d$, differ by at least order $B^{-2}$ on the triangle, or have $s_g+s_b$ at least order $B^{-4}$. This replaces a small difference of common probabilities with a small probability of an unusual event.

## 4. Upper bound with early stopping and a hard cost cap

Write $\tau=B^{-4}$ and $n=\tau^{-1}+4^{-L}\tau^{-2}$. Multiplicative constants in this section are fixed, independent of $B,L$. Use a large constant times $n$ attempts per trial type.

1. Measure the five disagreements, $\lambda$ (twice the two-yes probability) and $A_1(\psi_b)$ (twice the probability of yes then no). Reject the static source when one of these statistics departs from its prescribed value by more than a small constant times $n^{-1/2}$. This includes $A_1(g)=1/2$ as a known quantity.
2. For both starts, compare the all-no probability in (4) with its predicted static value, using $m=L-1$ to allow for the optional first question. Reject when the departure is larger than a sufficiently small constant times $\tau$. Stop each sequence on its first failure. For $L=2$ just use the short protocol of section 2.
3. Cap total intervention count at a sufficiently large constant times $n$. If the cap is hit, reject the static source. Under (2) the expected number of interventions per attempt is bounded independently of $L$ by (4). Markov makes this extra rejection probability small. Under the clock hypothesis the cap can only help reject the source.

Here are the error estimates. By Bernoulli variance bounds and a union bound, except with arbitrarily small fixed probability all preliminary estimates are within a small constant times $n^{-1/2}$ of their true values. On passing, $e_0=O(n^{-1/2})$ with as small a prefactor as needed. Thus (3) and (5) imply some $s_h\ge c\tau$. If $s_g+s_b$ is too large to use the local argument (5), the same conclusion is immediate. In (4) the changes in the term $A_1(h)\lambda^{m-1}$ due to the admitted preliminary errors are at most an arbitrarily small constant times $\tau$ because
$$
     \lambda\le 1/3,\qquad n^{-1/2}\le 2^L\tau,\qquad
     \sup_{L\ge3} 2^L L (1/3)^{L-3}<\infty .
$$
The term $s_h(1-\lambda^{m-1})$ is at least $2s_h/3$. Under the source the joint event probability is $p_0=O(4^{-L})$. To detect a positive shift $\Delta\ge c'\tau$, the variance bound with the *actual* probability is proportional to
$$
         \frac{p_0+\Delta}{n\Delta^2}
          \ \le\ \frac{C}{n}\left(\frac{4^{-L}}{\tau^2}+\frac1\tau\right).
$$
Choosing the fixed trial multiplier sufficiently large proves the desired error bound on both hypotheses. No uniform tail approximation at a vanishing probability and no postselection without cost is needed.

## 5. A clock that hides almost all of its error in one direction

For each sufficiently large real $B$ let $n_0=\lfloor B/4\rfloor$. Dirichlet gives $1\le q\le n_0$ and $0\le r\le q$ with $|q\alpha-r|\le1/(n_0+1)$. Put $M=\lfloor B/(2q)\rfloor$, $F=3Mq+1$, and use the three frequencies
$$
                 F-3q,\quad F,\quad F+3q
$$
with weights $1/4,1/2,1/4$. All are positive and at most $3B$. Assign the four dates $0,1/3,v=(Mr+t)/F,d'=1/(6q)$ in a window of length $1/3$. Use the rank-one construction of [UNDATED](UNDATED.md). At lag $y$ the centered complex correlation is
$$
                    \zeta(Fy)\,[1+\cos(2\pi\,3qy)]/2 .
$$
Write $D_0=\sin^2(\pi(r-q\alpha)/F)=O(B^{-4})$, using $F\ge 3B/4$. The vectors $x_o,x_a,x_d$ agree exactly with (2) after one isometric identification. In the same coordinates,
$$
 x'_b=\zeta(t)(1-D_0)e+\xi z+\sqrt{2D_0(1-D_0)}\,w,
           \qquad |\xi|=D_0                                     \tag{6}
$$
for a unit $w$ orthogonal to $V=\operatorname{span}_{\mathbb C}(g,e,z)$, with its phase chosen appropriately. Indeed $3qv=r-(r-q\alpha)/F$ and $3qd'=1/2$. The fourth coefficient in the full space follows by unit norm. This is an actual finite clock, with exactly one extra dimension.

Let $\delta=\sqrt{D_0}$, $u_i=\psi_i$ for (2), $v_i=\psi'_i$ for this clock, and $\Pi=\Pi_V$. They obey
$$
  \|v_i-u_i\|=O(\delta),\qquad \|\Pi v_i-u_i\|=O(\delta^2).
$$
In addition there is a linear $J:V\to V+\mathbb C w$ with
$$
  \Pi J=I,\qquad \|J-I\|=O(\delta),\qquad
                   \langle v_i,Jy\rangle=\langle u_i,y\rangle .   \tag{7}
$$
Take $Jy=y+w\langle u_b-\Pi v_b,y\rangle/\langle v_b,w\rangle$. The denominator has magnitude $\delta\sqrt{1-D_0}$. For $i\ne b$ the identity is automatic. This property controls arbitrarily long sequences of no answers even when the competitor has larger dimension.

## 6. A uniform bound on a sequence ending at the first yes

Break an adaptive protocol into segments. A segment starts on a fresh preparation or immediately after a yes. It stops on the next yes, reset or end. Conditional on the past and the random seed, its list of questions along the no path is deterministic. After a yes the input to the next segment is the corresponding yes vector up to an immaterial phase. This reset property is essential.

**Length of a projected path.** For any fixed finite family of ideal unit vectors $u_i$ and any sequence of labels $i_j$, set
$$
 a_j=\langle u_{i_j},r_{j-1}\rangle,\qquad r_j=r_{j-1}-a_j u_{i_j}.
$$
Then $\sum_{j=1}^m|a_j|\le C\|r_0\|$ uniformly in every finite list. This belongs to the established bounded-variation theory of matrix products. See [Vladimirov, Elsner and Beyn](https://doi.org/10.1016/S0024-3795(00)00094-X). A proof for the needed case follows.

Induct on the number of labels, proving the stronger bound $C\sqrt{\|r_0\|^2-\|r_m\|^2}$. It is immediate for one label. Cut the list into shortest successive blocks containing every label, then a possibly empty incomplete block. Each complete block except its last step uses fewer labels. By induction and the last step, the length of the block is at most $C'$ times the square root of its squared norm loss. Within the span of the normals, the maximum absolute inner product with a normal is at least a fixed positive multiple of the norm, by compactness. The start of the block differs by at most the block length from a point orthogonal to each normal in turn. Thus a uniform positive fraction of the squared norm **in that span** is lost in every complete block. Orthogonal components are unchanged. Sum the geometric length bounds and use the first block's loss to control the initial norm in the span. The incomplete block is bounded by induction. This proves the stronger claim.

**Compare complete first-yes distributions.** Use $r_0=g$ or one of the $u_i$ and the corresponding $s_0=g$ or $v_i$ on the clock side. Let $s_j,b_j$ be defined as above using $v_i$. The vector of square roots of the outcome probabilities for this segment is
$$
                       (|a_1|,\ldots,|a_m|,\|r_m\|)
$$
and similarly for $b_j,s_m$. Write $\Delta_j=s_j-Jr_j$. By (7),
$$
 b_j-a_j=\langle v_{i_j},\Delta_{j-1}\rangle,\qquad
 \Delta_j=(I-v_{i_j}v_{i_j}^*)\Delta_{j-1}
                      +a_j(Ju_{i_j}-v_{i_j}).
$$
Stack the already emitted amplitude differences with $\Delta_j$. Splitting the previous vector into its projection and complement preserves this stack's norm before adding the final error term. Its norm is therefore at most
$$
        \|\Delta_0\|+\sum_{j\le m}|a_j|\,\|Ju_{i_j}-v_{i_j}\|
                         \le C\delta .
$$
Replacing the last coordinate by the difference of survival norms costs at most another $O(\delta)$. With $H^2(P,Q)=\sum(\sqrt P-\sqrt Q)^2$ we have **$H^2\le C\delta^2$ for the entire segment**, of any length.

**Short segments need a sharper bound.** Suppose $m\le1/\delta$. The preceding estimate implies $\|s_j-r_j\|\le C\delta$ at every step, and
$\sum |b_j|\le \sum |a_j|+\sqrt m(\sum|b_j-a_j|^2)^{1/2}\le C$.
Write $l_j=\Pi s_j-r_j$. For $i=i_j$,
$$
 l_j=(I-u_iu_i^*)l_{j-1}
       -u_i\langle v_i-u_i,s_{j-1}\rangle-b_j(\Pi v_i-u_i).
$$
The coefficient in the middle term is $O(\delta^2)$ since the outside component of $s_{j-1}$ is $O(\delta)$ and the inside part of $v_i-u_i$ is $O(\delta^2)$. When summing these middle terms, pair the final vector with any ideal unit vector and move each subsequent projection to the other side of the inner product. The sum of the absolute coefficients from this **reversed ideal path** is uniformly bounded by the length result above. The last terms are bounded using $\sum|b_j|\le C$. Since $\|l_0\|=O(\delta^2)$, this proves $\|l_j\|\le C\delta^2$ at every prefix. Hence $|a_j-b_j|\le C\delta^2$ and
$$
                     |\|r_m\|^2-\|s_m\|^2|\le C\delta^2 .        \tag{8}
$$
If the first question repeats the preceding yes label, both distributions have deterministic immediate success. Otherwise $\|r_1\|$ is bounded below by a positive constant. On $u_i^\perp$ the next complementary projection has minimum norm ratio at least $|\langle u_i,u_j\rangle|\ge1/2$ by Cauchy–Schwarz. Thus $\|r_m\|^2\ge c4^{-m}$. Divide (8) by $\|r_m\|+\|s_m\|$ to compare the final square roots. In total $H^2\le C(m+4^m)\delta^4$. For $m>1/\delta$ the earlier long bound is already at most $C4^m\delta^4$ for small $\delta$. Every segment of at most $L$ questions therefore has
$$
                  H^2\le C\min\{B^{-4},4^L B^{-8}\}.             \tag{9}
$$
No lower bound on a nonterminal yes probability is needed. In particular small or zero probabilities do not invalidate the Taylor-scale estimate.

## 7. Feedback, stops and the lower bound

For distributions of a prefix $P,Q$ with conditional extensions $P_h,Q_h$, direct expansion gives
$$
 H^2(PP_h,QQ_h)=H^2(P,Q)+\sum_h\sqrt{P(h)Q(h)}\,H^2(P_h,Q_h).
$$
The weights sum to at most one. A protocol capped at $N$ interventions uses at most $N$ nonempty segments, padded by identical deterministic stops as needed. Shared randomization can be revealed as part of the transcript. Iterate (9) and use total variation $\le H$ by Cauchy–Schwarz. Errors at most $1/3$ require total variation at least $1/3$. Hence $N$ is at least a positive constant times $\max(B^4,4^{-L}B^8)$, equivalent to (1). A protocol with a bound on the larger **expected** cost has the same order by truncation at a sufficiently large multiple of that expectation, allowing a smaller constant separation. This completes the proof.

## 8. What this adds and where it stops

[Temporal dimension witnesses](https://arxiv.org/abs/1811.12259) and [temporal purity bounds](https://arxiv.org/abs/1909.06233) already use sequences of measurements to constrain a hidden system. [Sequential state tests](https://arxiv.org/abs/1607.03236) and [multiple-shot discrimination of von Neumann measurements](https://arxiv.org/abs/1810.05122) study different access models. Here one static four-label source is compared to **all** time translates subject to a frequency budget and a rank-one promise. The order in (1) joins the arithmetic obstruction, the probability of undetected amplitude, and a feedback lower bound. I did not find this exact comparison in the sources checked.

The upper bound would need a new argument for arbitrary-rank questions. A yes may preserve hidden information, and the orthogonal complement of two high-rank ranges need not test the desired complex line. The lower bound still applies to any enlarged competitor class containing (6). Finite laboratory resolution, label drift or apparatus memory are separate sources of error. Equation (1) describes ideal observations and fixed error probabilities. Its constants are not a laboratory sample-size prescription.

### Formal proof boundary

Lean verifies [the alternating formula](ModularTime/NoAlternation.lean) and the [uniform variation estimate for any finite family](ModularTime/NoLength.lean). It proves [the amplitude estimate](ModularTime/NoStack.lean), [the reverse-path estimate](ModularTime/NoReverse.lean), [both segment bounds](ModularTime/NoHellinger.lean), [their probabilistic interpretation](ModularTime/NoOutcome.lean), and [composition through adaptive choices](ModularTime/NoFeedback.lean). [Depth.adaptive](ModularTime/NoDevice.lean) uses a single constant for every competitor of the indicated form. In (6) the change along the original yes-vector space has norm $D_0$, and the component along $w$ has norm $\sqrt{D_0(1-D_0)}$. Thus `fromExtra` applies with $d=\sqrt{D_0}$ for $D_0\le3/4$. The formal comparison permits any matched starts satisfying the bounds, including the preparation and each yes branch. It omits a deterministic repeat immediately after a yes, which can be simulated classically. The extension from fixed coins to arbitrary shared randomization follows by averaging the conditional advantage. The physical instantiation, geometric estimate (5), concentration and optimization of trial counts in this note are analytic. The arithmetic proof in [WINDINGS](WINDINGS.md) is formal for the quarter turn.

[Independent model checks](verification/depth.py) test projections, short and long segments, first-yes laws and feedback on the actual nearby clocks. Machine-checked portions and remaining analytic steps are listed in [VERIFICATION](VERIFICATION.md).

