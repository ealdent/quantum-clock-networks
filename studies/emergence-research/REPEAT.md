# How long do short calibrations predict the answers?

A calibration records at most three consecutive yes/no answers. A reader then makes $N$ measurements, from the same settings, on one new system. Each time the reader sees an answer they may or may not be allowed to change the remainder of the schedule.

**Candidate sharp law.** Fix a finite-dimensional reference satisfying the visibility and connectivity assumptions below. Allow competing realizations of arbitrarily high dimension. Let $\epsilon$ bound every absolute probability error in the calibration. Use blocks of lengths $m_1,\ldots,m_r$ with $\sum_j m_j=N$. The reader can choose a whole block based on earlier blocks. Within the block its settings are fixed. The largest change in the probability of any event in the answers is at most
$$
 \boxed{\quad \min\{1,\ C\epsilon\, L^2\},
       \qquad L=\sum_{j=1}^r\sqrt{m_j} .\quad}                       \tag{1}
$$
The constant can depend on the reference. A [single fixed five-level clock](FEEDBACK.md) admits matching lower bounds up to constants, for every choice of block lengths as $N$ grows. The score is total variation for the **entire distribution**, not an average single-answer error.

| Calendar for choosing settings | Error scale before saturation | Horizon for a guarantee tending to zero |
|---|---|---|
| All chosen at the start | $N\epsilon$ | $N=o(\epsilon^{-1})$ |
| $r$ equal blocks | $rN\epsilon$ | $rN\epsilon=o(1)$ |
| One new decision after each answer | $N^2\epsilon$ | $N=o(\epsilon^{-1/2})$ |

In particular, feedback can resolve distinctions invisible to every fixed schedule of the same length. This statement concerns the laws of successive interventions. The time spanned by the clock labels, the number of trials needed for calibration, and the cost of implementing an arbitrary label are separate resources.

[Exact theorem](THREE.md) · [Sharpness and a reproducible experiment](FEEDBACK.md)

## 1. Calibration and the role of the reference

Use the [three-test experiment](THREE.md). Regard complex spaces as real spaces with the real part of the inner product. Let $d$ be the **real** dimension of the reference $H$, $w=ig$, $K=w^\perp$, $v_i=P_i g$, $v_e=g$ for the dummy label. Use $Q_i,v'_i,g'$ for the competitor. An initial mixed state in a competitor may be purified. We assume the same fixed Lüders questions throughout each experiment. There is no intermediate operation other than choosing the next label, recording the answer and applying its projection.

We need a finite basis of $K$ chosen from the $v_i$ including $g$. On a finite connected graph of actual settings (anchors), take edges with $|c_{ij}|=|\operatorname{Im}\langle v_i,v_j\rangle|\ge\gamma>0$. There are at least two anchors. Every other actual setting must have an edge this large to an anchor. For a finite reference list, this follows from the conditions of [the exact theorem](THREE.md). For a complete nonconstant homogeneous orbit with the stated spanning property, take a basis as above. The norm of the component of $P_i w=i v_i$ in $K$ is $\sqrt{p(1-p)}>0$, independent of $i$. Some inner product with a basis vector is therefore bounded below in magnitude uniformly. Connect the finitely many non-dummy basis labels by finite paths and lower $\gamma$ as necessary. One can include every non-dummy basis member among the anchors.

The calibration assumption is entrywise error at most $\epsilon$ in (1) of [the records note](RECORDS.md) **through depth three**. No appeal to a known Hamiltonian, to bounded energies or to smoothness of the competing questions is made. Constants are uniform in the size of the competing space and the length of the future experiment. They need not stay small when the frame becomes singular or the graph nearly disconnects.

## 2. A linear bound on the inferred compression

There is a real isometry $W:H\to H'$ taking $g$ exactly to $g'$ with
$$
             \kappa=\sup_i\|W^*Q_i W-P_i\|\le C_0\epsilon .          \tag{2}
$$
Notice the **linear** error. The error of $Q_iW-WP_i$ itself may be of order $\sqrt\epsilon$. An estimate based only on the norm of that error would lose precision. It is enough to prove (2) for sufficiently small $\epsilon$, since total variation is always at most one.

Here is a proof keeping the first and second powers separate. All $O$ constants in this section depend only on fixed frame data. By the reconstruction identities in [section 2](THREE.md#2-proof-from-the-probabilities), the following entries are accurate to $O(\epsilon)$ uniformly:
$$
 (v_j,v_k),\quad(v_j,P_i v_k),\quad(P_i v_j,P_i v_k),\quad(P_i v_j,P_j v_i).
$$
The third equals the second. Map an orthonormalization of the chosen basis of $K$ to the same orthonormalization of the primed columns, starting with $g,g'$. This gives an isometry $V:K\to H'$ with $Vg=g'$ and $Vv_b=v'_b+O(\epsilon)$ **on the basis**. Indeed the coefficients in Gram–Schmidt are smooth near the fixed positive definite Gram matrix. Write $\Pi=VV^*$. For all $i,j$, put
$$
       x_{ij}=Q_i v'_j,\qquad y_{ij}=V^*x_{ij},
       \qquad s_{ij}=(I-\Pi)x_{ij}.
$$
The inner products against the basis give $y_{ij}=\pi_K P_i v_j+O(\epsilon)$. Subtracting the known compressed inner products gives
$$
 \begin{split}
      (s_{ij},s_{ik}) &= c_{ij}c_{ik}+O(\epsilon),\\
      (s_{ij},s_{ji}) &=-c_{ij}^2+O(\epsilon).
 \end{split}                                                       \tag{3}
$$
This uses no norm approximation to $v'_j$ for nonbasis $j$.

For each $i$ choose an incident large edge to $j(i)$ and put
$t_i=s_{i,j(i)}/c_{i,j(i)}$. Its norm is $1+O(\epsilon)$. From (3), any two such choices at the same vertex differ by $O(\sqrt\epsilon)$ in norm, as do choices on the two sides of one large edge. The finite anchor paths therefore allow one **common** unit vector $z\perp VK$ with $\|z-t_i\|=O(\sqrt\epsilon)$ uniformly. Define $W|_K=V$ and $Ww=z$. Since all norms squared are accurate to $O(\epsilon)$, $(z,t_i)=1+O(\epsilon)$. Also $\|s_{ij}-c_{ij}t_i\|=O(\sqrt\epsilon)$ and $(t_i,s_{ij})=c_{ij}+O(\epsilon)$. Expanding $(z-t_i,s_{ij}-c_{ij}t_i)$ proves
$$
                     (z,s_{ij})=c_{ij}+O(\epsilon).                 \tag{4}
$$
Equations (3)–(4) and the basis estimates fix the compression of $Q_i$ on $K\times K$ and $w\times K$ to $O(\epsilon)$.

For the final diagonal entry, abbreviate $j=j(i)$, $x=x_{ij}$, $y=y_{ij}$, $c=c_{ij}$. The equation $Q_i x=x$ implies
$$
        (t_i,Q_i t_i)
       =c^{-2}\big[\|x\|^2-2\|y\|^2+(Vy,Q_i Vy)\big].
$$
All entries on the right have error $O(\epsilon)$ against their ideal values. In the reference $t_i$ is replaced by $w$. Furthermore
$$
         (I-\Pi)Q_i t_i=t_i-c^{-1}(I-\Pi)Q_i Vy.
$$
By expanding $y$ in the basis, the right side lies within $O(\sqrt\epsilon)$ of a bounded multiple of $t_i$. Hence $(z-t_i,Q_i t_i)=O(\epsilon)$ since $z-t_i\perp VK$ and $(z-t_i,t_i)=O(\epsilon)$. The quadratic remainder is also $O(\epsilon)$. This proves (2).

## 3. One fixed block

For a predetermined sequence of $m$ tests, use $P_a$ and $Q_a$ for the ordered products along answer word $a$, last projection on the left. Let $\|\cdot\|_2$ denote the Hilbert–Schmidt norm over the $d$ real input columns, $D=WW^*$. Then
$$
 \begin{split}
  \left(\sum_a\|Q_a W-WP_a\|_2^2\right)^{1/2}
       &\le 2\sqrt{dm\kappa},\\
  \left(\sum_a\|W^*Q_a W-P_a\|_2^2\right)^{1/2}
       &\le 11dm\kappa . 
 \end{split}                                                       \tag{5}
$$
The first inequality holds for the reversed schedule too, so the maps from $D^\perp$ back into $D$ have the same bound when stacked over the answers. Here and below $D^\perp$ denotes the complementary subspace. The crucial point is the absence of a logarithm or an extra square root in the second estimate.

**Random reflections.** Write $A_i=2P_i-I$, $B_i=2Q_i-I$ in schedule order. The real orthogonal two-point Hadamard transform on the outcome index takes the pair of one-step answer maps to $I/\sqrt2,A_i/\sqrt2$. Tensoring this transform over the word takes products to $2^{-m/2}A_m^{b_m}\cdots A_1^{b_1}$, and likewise for $B$. It preserves both sums of squares in (5). This manipulation is an identity for fixed schedules, with no randomization required in the experiment.

On the real Hilbert space of maps from $H$ to $H'$ with the Hilbert–Schmidt norm define $R_i X=B_i X A_i$. These are orthogonal involutions. Let $b_i$ be independent fair bits, $\sigma_i=2b_i-1$, $G_i=R_1^{b_1}\cdots R_i^{b_i}$ (composition, rightmost first), $G_0=I$, $X_i=G_i W$. Each $G$ acts as $G X=U X V$ with orthogonal $U,V$. Thus
$$
             (GX)^*(GY)=V^*X^*YV.                                \tag{6}
$$
Multiplying a transformed error on the left by the inverse $B$ product, or taking the adjoint of a compressed error and multiplying on the right by the $A$ product, shows that the left sides of (5) equal respectively
$$
        \|X_m-X_0\|_{L^2},\qquad \|X_0^*(X_m-X_0)\|_{L^2},
$$
where the random norm is computed with Hilbert–Schmidt norms inside it.

Set $Z_i=R_iW-W$. Then from (2)
$$
 \|Z_i\|_2^2
   =2d-2\operatorname{Tr}(W^*B_i W A_i)\le 4d\kappa=:\rho^2,\qquad
 \|W^* Z_i\|_2\le2\sqrt d\,\kappa.
$$
The forward and backward sums below are a discrete version of a Lyons–Zheng decomposition. Put
$$
 F_i=\sigma_i G_{i-1} Z_i,\qquad
 T_i=-\sigma_i G_i Z_i,\qquad
 \Delta_i=X_i-X_{i-1}=(F_i+T_i)/2.                                 \tag{7}
$$
The identity holds separately for each bit since $R_i Z_i=-Z_i$. The $F_i$ are martingale differences. After applying the same random isometry $G_m^{-1}$ to all terms, $G_m^{-1}T_i=-\sigma_i R_m^{b_m}\cdots R_{i+1}^{b_{i+1}}Z_i$ are martingale differences in reverse order. No assumption of stationarity of a random walk is needed.

Either sum on any interval of length $k$ has $L^2$ norm at most $\sqrt k\,\rho$ and $L^4$ norm at most $3^{1/4}\sqrt k\,\rho$. For the latter average $\|x\pm z\|^4$ with $x$ the preceding partial sum. The result is bounded by $\|x\|^4+6\rho^2\|x\|^2+\rho^4$. Sum using the second moment bound. The same two estimates hold for any increment of $X$, by (7) and the triangle inequality. This proves the first line of (5).

**The second-order estimate.** The sum $\sum_i X_{i-1}^*\Delta_i$ has norm at most $2m\sqrt d\,\kappa$ pointwise by (6). To obtain $X_0^*(X_m-X_0)$ subtract $A=\sum_i(X_{i-1}-X_0)^*\Delta_i$. Exactly
$$
 \begin{split}
  2A={}&\sum_i(X_{i-1}-X_0)^*F_i +\sum_i(X_i-X_m)^*T_i\\
       &+(X_m-X_0)^*\sum_i T_i-\sum_i\Delta_i^*T_i .
 \end{split}                                                       \tag{8}
$$
The first sum has $L^2$ norm at most $\rho^2\sqrt{m(m-1)/2}$ by orthogonality of martingale differences and $\|X^*Y\|_2\le\|X\|_2\|Y\|_2$. The second has the same bound by (6) after applying $G_m^{-1}$ to both factors. The transformed $X_i-X_m$ depends only on the later bits. The third costs at most $\sqrt3\,m\rho^2$ by the fourth moments. The last costs at most $m\rho^2$ pointwise. Thus
$$
 \|X_0^*(X_m-X_0)\|_{L^2}
 \le [2\sqrt d+2d(\sqrt2+\sqrt3+1)]m\kappa
 \le 11dm\kappa .
$$

## 4. Feedback between blocks

Represent all branches after any number of blocks as a vector in a direct sum over the answer strings. Its norm is one. At each stage split the competing vector into the range of $W$ on each branch and its orthogonal complement. Let $b$ be the norm of the complement, $a$ the norm of the difference in the range from the embedded reference. Both start at zero. For a new block of length $m$ set $l=2\sqrt{dm\kappa}$. Then
$$
            b'\le b+l,\qquad
            a'\le a+11dm\kappa+l b.                               \tag{9}
$$
Indeed the whole block is an isometry with all outcomes retained. The restriction from either component to the other has operator norm at most $l$ by (5), including the reversed-schedule estimate. The error within the range costs the second line of (5). Different blocks chosen at different earlier answer strings give a direct sum of these bounds. Independent private randomness may be conditioned on and averaged at the end.

Finally the distance in total variation is at most $a+b^2/2$ by orthogonality and Cauchy–Schwarz for the two lists of norms on the range. Summing (9) proves (1), for example with $15d C_0$ in the small-error regime. For $N=0$ the distance is zero. The proof also permits earlier stopping within a predetermined schedule if unused results are ignored.

The [matching example](FEEDBACK.md) matters here. A per-step norm estimate alone might suggest the same worst case for every way of scheduling the tests. The restriction to fixed blocks has an observable consequence.

## 5. Earlier results and checks

There are related bounds with different data and error criteria. [Das et al.](https://arxiv.org/abs/2110.01041) robustly certify specific multi-outcome measurements from temporal inequalities. [Gao's sequential bounds, with a proof by O'Donnell and Venkateswaran](https://arxiv.org/abs/2103.07827), control accumulation of failure and disturbance along a desired sequence. [Amini et al.](https://arxiv.org/abs/2512.05770) study stability and long-run behavior for imperfectly observed trajectories. The question here compares **all** answer probabilities under two realizations that match short calibrations. No outcome along the future schedule has to be likely.

The forward and backward martingale method and its application to iterated integrals have precedent. See [Bass, Hambly and Lyons, section 3](https://ems.press/content/serial-article-files/31497#page=11). The proposed contribution here is the conversion of a real compression into an error for the whole instrument tree, including the dependence on the individual block lengths. Neither the Hadamard identity nor the martingale decomposition in isolation is a claim to priority. See [Consensus searches C399–426](CONSENSUS.md#c399).

The [numerical check](verification/records.py) compares the two expressions for each root-mean-square error in (5) on 20 small blocks by enumerating both answer words and reflection words. The maximum discrepancy was below $7\times10^{-15}$. It also reconstructs longer laws from depth-three data. This note gives an analytic proof, with the exact case in [Lean](ModularTime/ThreeTomography.lean). [SYMMETRY](SYMMETRY.md) extends the argument to a dimension bound imposed on a possibly mixed physical system.
