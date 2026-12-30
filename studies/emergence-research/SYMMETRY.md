# When a mixed clock can hide a coherent change

A bound on the size of the measured system does not bound the size of its purification. Does a source with imperfect purity undo the improvement found for a [pure clock of the same dimension](FEEDBACK.md#6-matched-dimension-changes-the-answer)?

**Candidate theorem.** For a generic finite clock the improvement survives *arbitrary* mixing. A special symmetry lets even two stationary populations reproduce the sensitivity obtained by adding levels. In that case there is a sharp transition governed by how close the populations are to equal. This is a statement about a physical dimension bound **before purification**.

Use [REPEAT](REPEAT.md), including the finite basis, connected anchors, fixed binary Lüders tests, pure reference, and all probabilities through depth three accurate to $\epsilon$. Let the reference have complex dimension $n$. Require a competitor on at most $n$ levels with any density matrix $\rho$. Define
$$
 L=\sum_j\sqrt{m_j},\quad b=|2\lambda_{\max}(\rho)-1|,\qquad
 u=\frac{\epsilon}{b+\sqrt\epsilon}.
$$
A measurement schedule can use answers from previous blocks to choose the next $m_j$ questions. All distances below are for the full answer distribution, uniformly over these policies. Constants may depend on the reference.

1. If no antiunitary $C$ commutes with every reference question, the distance is at most $O(\min\{1,\epsilon L\})$. In fact the competing state has largest eigenvalue at least $1-O(\epsilon)$. A [five-level ground clock](FEEDBACK.md) realizes the order of this bound.
2. If such a $C$ exists and $Cg\perp g$, the bound is
   $$
     \boxed{\quad O\left(\min\{1,\epsilon L+u^2L^2\}\right).\quad}       \tag{1}
   $$
   A single six-level reference attains this order, for **every** $0\le b\le1$, all small $\epsilon>0$ and all sufficiently long block schedules. The competitor has the **same Hamiltonian**, the same test rank and a stationary mixture on its two extreme levels. It need not have an initial ground state.
3. These alternatives cover a visible full orbit with a simple ground in dimension $n>1$. The second requires reflection symmetry of the energy list. In particular, for $n\ge3$ it is impossible if all positive pairwise gaps are distinct. The symmetry is about the questions at each individual label. Reversibility upon sending $t$ to $-t$ would be a different property.

When $b$ is bounded below the condition for a vanishing worst-case guarantee is $\epsilon L\to0$. At $b=0$ it is $\sqrt\epsilon L\to0$. For intermediate imbalances one needs $uL\to0$. These are worst cases over the indicated examples. They need not be tight for every symmetric clock. At exact calibration use [THREE](THREE.md).

## 1. Structure supplied by the questions

A complex orthogonal projection $E$ commuting with all $P_i$ has $iEg$ real-orthogonal to every $P_jg$, including the dummy. This follows since $EP_j$ is self-adjoint. Visibility gives $Eg\in\mathbb Rg$, so $Eg=0$ or $g$. The complex span of the $P_jg$ is everything. Hence $E=0$ or $I$. By the spectral theorem applied to real and imaginary Hermitian parts, the complex-linear commutant consists of scalars.

Similarly a nonzero conjugate-linear map commuting with the $P_i$ is a multiple of an antiunitary since its squared modulus is scalar. Two antiunitaries differ only by a phase. The square of one must be $I$ or $-I$ by commuting with its own scalar square. In the second case it would be a skew-adjoint real operator, giving $Cg\perp_{\mathbb R} P_jg$ for every $j$ and thus $Cg=\pm ig$. This contradicts $C^2=-I$. Consequently $C$ is a conjugation. Every real-linear commuting map is of the form $aI+dC$ by splitting it into its complex-linear and conjugate-linear parts. Use $d=0$ in the absence of $C$.

For the full orbit $U_s C U_s^*$ is such an antiunitary too. With $H g=0$ this makes $Cg$ an eigenvector of every $U_s$, of some energy $M$. If $Hx=E x$, the same relation gives $H Cx=(M-E)Cx$. Therefore $M$ is the maximum energy, $Cg$ is orthogonal to $g$, and all energies come in reflected pairs including multiplicity. With an interior level and a reflected partner at least one gap repeats, also when the partner is the midpoint itself.

We use a finite-dimensional estimate repeatedly. The distance to the kernel of a fixed linear map into a normed space is bounded by a constant times the norm of the image. Restrict to a complement of the kernel and minimize on its compact unit sphere. This also works for the map $T\mapsto([T,P_i])_i$ with the supremum norm, even for infinitely many labels. Its finite-dimensional range admits a bounded linear projection, for instance by selecting a finite list of matrix entries separating its elements.

## 2. Finding a common basis without assuming a pure state

Write $s=\sqrt\epsilon$ and restrict first to sufficiently small positive $\epsilon$. Purify $\rho$ on at most $n$ columns. By [the real compression estimate](REPEAT.md#2-a-linear-bound-on-the-inferred-compression) there are real-linear maps $W_j$ from the reference to the physical competitor such that, with $*$ denoting the real adjoint for such maps,
$$
 \sum_j W_j^*W_j=I,\quad \rho=\sum_j |W_jg\rangle\langle W_jg|,\qquad
 \sum_j W_j^*Q_iW_j=P_i+O(s^2).                                 \tag{2}
$$
All matrix estimates are in operator norm, uniformly in $i$. Summing the squared errors of $Q_iW_j-W_jP_i$ on any unit vector and using idempotence in (2) bounds each such operator by $O(s)$. The same is true separately of the complex-linear and conjugate-linear parts.

At least one part $A$ has norm bounded away from zero by a constant depending on $n$. The commutators of $A^*A$ with $P_i$ are $O(s)$, so $A^*A$ is within $O(s)$ of a scalar bounded below. Thus the competitor has exactly $n$ levels, and the polar part of $A$ identifies the two spaces with
$$
                        Q_i=P_i+O(s).
$$
If this identification conjugates the space, it conjugates the density matrix too and preserves every real probability and eigenvalue. We now work in these coordinates.

Each $W_j$ is within $O(s)$ of the real commutant. Set
$$
 W_j=L_j+F_j,\quad L_j=a_j I+d_j C,\quad \|F_j\|=O(s),\quad
 p=\sum |a_j|^2,\quad q=\sum |d_j|^2,\quad z=\sum\bar a_j d_j .
$$
Again omit conjugation terms when absent. The real identity $\sum L_j^*L_j=(p+q)I+2z C=I+O(s)$ implies $p+q=1+O(s)$ and $z=O(s)$. Thus
$$
          \rho=p|g\rangle\langle g|+q|Cg\rangle\langle Cg|+O(s) . \tag{3}
$$
Norms are equivalent in this fixed dimension. In case 1, all components of $W_jg$ perpendicular to $g$ are $O(s)$, so their total probability is $O(s^2)$. In case 2, $b=|p-q|+O(s)$ by orthogonality and the variational formula for the maximum eigenvalue.

## 3. Removing the common rotation

Put $\Delta_i=Q_i-P_i$ and use the real-linear map
$$
 K=\sum_j L_j^* F_j+\tfrac12\left(\sum_j L_j^*L_j-I\right).
$$
Its norm is $O(s)$ and $K+K^*=-\sum_jF_j^*F_j=O(s^2)$. Expanding (2) gives
$$
   \sum_j L_j^*\Delta_i L_j=[K,P_i]+O(s^2).
$$
The left side is $p\Delta_i+qC\Delta_iC+O(s^2)$ since $|z|=O(s)$. Project the right side to its complex-linear part, then replace the complex-linear part of $K$ by its skew-adjoint part $J$. Uniformly,
$$
         p\Delta_i+qC\Delta_iC=[J,P_i]+O(s^2).                    \tag{4}
$$

In case 1 take $G=J/p$. In case 2 split matrices into even and odd parts under $X\mapsto CXC$, denoted by $+$ and $-$. Put $G_+=J_+/(p+q)$. In the space of bounded families of odd Hermitian matrices, project $(\Delta_i^-)_i$ onto the range of $X\mapsto([X,P_i])_i$ for odd skew-adjoint $X$. Lift the projection by a fixed bounded linear section to obtain $G_-$. Its norm is $O(s)$. By applying the complementary projection to (4),
$$
   |p-q|\,\sup_i\|\Delta_i^--[G_-,P_i]\|=O(s^2).
$$
This argument works even at exactly equal weights. Set $G=G_++G_-$. Change competitor coordinates by $e^{-G}$, transforming the state, tests and $W_j$ together. Keep the same $L_j$, since $F_j$ remain $O(s)$. Reusing the symbols for the new matrices, we have
$$
 \begin{array}{ll}
  \text{case 1} & \|\Delta_i\|=O(\epsilon),\\
  \text{case 2} & \|\Delta_i^+\|=O(\epsilon),\quad
                \|\Delta_i^-\|=O(u).
 \end{array}                                                       \tag{5}
$$
Indeed $e^{-G}Q_i e^G=P_i+\Delta_i^{\rm old}-[G,P_i]+O(s^2)$. In case 2 the odd part is $O(s)$ and its product with $|p-q|$ is $O(s^2)$. Since $b+s\le |p-q|+O(s)$ these imply (5).

## 4. From operators to the whole record

**Contribution from the source.** For an event in the tree of the reference let $M$ be its effect, the sum over its leaves of the adjoint product times the product. This is a positive contraction in the real algebra generated by the $P_i$. Every $L_j$ commutes with $M$. Define $K$ again in the new coordinates. The expansion preceding (4) and (5) now give $[K,P_i]=O(\epsilon)$, including the conjugate-linear part. In fact the two leading contributions are $(p+q)\Delta_i^+$ and $(p-q)\Delta_i^-$, and the cross terms are $O(s^2)$. By section 1, $K$ is $O(\epsilon)$ from the real commutant. It follows uniformly, without multiplying an error by the word length, that
$$
  \sum_j W_j^* M W_j=M+[M,K]+O(\epsilon)=M+O(\epsilon).
$$
The probability for this event using $\rho$ and the reference tests differs from the reference probability by $O(\epsilon)$.

**Contribution from the tests.** Two lists of projections on the same space at supremum distance $a$ give event effects within $O(a L)$ in operator norm. Apply the first estimate for a [fixed block](REPEAT.md#3-one-fixed-block) with $W=I$ and the improved reflection error $O(a)$, then telescope blocks as in [FEEDBACK](FEEDBACK.md#6-matched-dimension-changes-the-answer). Supremize over unit inputs. This proves case 1 for $L\ge1$.

For case 2 use $X_i=[\Delta_i^-,P_i]$ and replace $Q_i$ by
$$
                        R_i=e^{X_i}P_i e^{-X_i}.
$$
This costs $O(\epsilon L)$. Indeed $[X_i,P_i]$ is the off-diagonal part of $\Delta_i^-$ with respect to $P_i$. Both diagonal blocks of $\Delta_i$ are $O(\|\Delta_i\|^2)$ by the projection equation. Equation (5) and the exponential remainder give $\|Q_i-R_i\|=O(\epsilon)$. More importantly
$$
  \|R_i-P_i\|=O(u),\qquad
  \left\|\tfrac12(R_i+CR_i C)-P_i\right\|=O(u^2)
$$
since $CX_iC=-X_i$. If $D$ is the difference in event effects for $R$ and $P$, then $\|D\|=O(uL)$. Also $\|D^+\|=O(u^2 L^2)$. For the latter use the two-block *space* $R_i\oplus CR_i C$ with the isometry $x\mapsto(x,x)/\sqrt2$. Its compression error is $O(u^2)$, so sections 3–4 of [REPEAT](REPEAT.md) give the bound for every input, including adaptive trees. Averaging the effect over the two summands gives exactly its even part.

Finally $\|\rho-C\rho C\|_1=O(b+s)$ by (3) in the new coordinates. Even and odd Hermitian matrices are trace-orthogonal over the reals. Thus the effect change costs at most
$$
              O(u^2L^2)+O((b+s)uL)=O(u^2L^2+\epsilon L).
$$
This finishes (1). The empty experiment has distance zero. No frame constants on the competing system have been assumed.

## 5. A six-level example for the entire transition

Use two sectors of three levels. Each sector contains a two-dimensional active space with basis $d=\pm1$ and a spectator $f_0$ or $f_1$. Write the active basis using the sector qubit $A$ and the qubit $D$ as in [FEEDBACK](FEEDBACK.md#1-one-reference-and-its-competing-family). On each sector put $T=\operatorname{diag}(1,i,1)$ in this order. Let $C$ conjugate coordinates, interchange the sectors and apply $T$. This is an involution. In sector zero use the three real orthonormal vectors
$$
 g=(|0,+_X\rangle+f_0)/\sqrt2,\quad
 z=(|0,+_X\rangle-f_0)/\sqrt2,\quad
 e_\pm=(z\pm |0,-_X\rangle)/\sqrt2 ,
$$
where the energy basis is $g,e_+,e_-$ and $z$ is auxiliary. Their energies are $0,\sqrt2,\sqrt3$ respectively. In sector one use their $C$ images with the reflected energies $\sqrt7-E$. Put $h=Cg$.

Use the rank-two test $P_\theta$ of (2) in [FEEDBACK](FEEDBACK.md) on the active spaces, zero on both spectators. Its translates satisfy $C P_\theta(t) C=P_{-\theta}(t)$. This follows from $CHC=\sqrt7 I-H$ and the exchange of the two entries in each Bloch vector. The reference uses $g$ and $\theta=0$. The six energies are distinct. $P_0g=(|0,+_X\rangle+|1,+_X\rangle)/(2\sqrt2)$ has nonzero overlap with all six eigenvectors. In the lower sector $\langle +_X,T+_X\rangle=(1+i)/2$ and $\langle -_X,T+_X\rangle=(1-i)/2$, so the combinations in $Ce_\pm$ do not cancel. Visibility and connectivity follow from [THREE, section 3](THREE.md#3-which-clocks-satisfy-the-test).

Use the same clock with tilt $\theta$ and source
$$
       \rho_r=\tfrac{1+r}{2}|g\rangle\langle g|+
                  \tfrac{1-r}{2}|h\rangle\langle h|,\qquad |r|=b.
$$
For an arbitrary word the second probability is the first with tilt reversed. The derivative bounds of [FEEDBACK](FEEDBACK.md#1-one-reference-and-its-competing-family) give calibration error at most $6\theta^2+3b|\theta|$.

The phases available in the closure are an upper-sector matrix $V$ with arbitrary phases on $e_\pm$ and identity on $g$, together with the lower-sector matrix $e^{i\phi}T\bar V T^*$. This follows from rational independence of $\sqrt2,\sqrt3,\sqrt7$. Use ordinary longitude tests with $V=I$. At the final test take $V=2|g\rangle\langle g|-I$ on the upper sector and multiply the lower phase by $\xi=\pm1$. The same block policy, initial pass, endpoint accounting, score, and phase variable $\Phi$ of [FEEDBACK, sections 2–3](FEEDBACK.md#2-available-tests-and-the-policy) apply to the ground input.

**Detector calculation.** The compression of $V$ to the active part is $-|{-_X}\rangle\langle{-_X}|$. The new upper-right block of the signed detector restricted to the two active spaces is $e^{-i\phi}\cos\theta\,S$, where
$$
 S=|{-_X}\rangle\langle{-_X}|T|{-_X}\rangle\langle{-_X}|T^*
   =\tfrac14\begin{pmatrix}1+i&-1+i\\-1-i&1-i\end{pmatrix}.
$$
To check the score, write the two path amplitudes as in section 3 there. After extracting their common path weight, the ground-input contribution is
$$
  \frac{\cos^2\theta}{8}\operatorname{Re}
     \sum_{d,e=\pm1}(1-\sin\theta\,l_{de}) S_{de}
                   e^{i(d-e)\Phi/2},
$$
where $l_{de}=d$ if the previous answer was yes, $e$ otherwise. This uses $2c_ds_d=\cos\theta$ and $2c_d^2=1-d\sin\theta$. The terms with $l_{de}$ have zero real sum. The diagonal contributes $1/2$ and the off-diagonal contributes $-(\cos\Phi+\sin\Phi)/2$. Reversing the tilt reverses $\Phi$ and leaves the path law fixed. Hence
$$
        \boxed{\quad \mathbb E[\text{score}]
          =\frac{\cos^2\theta}{16}\,
             \mathbb E_q[1-\cos\Phi-r\sin\Phi].\quad}              \tag{6}
$$
In the reference this is zero.

Remove the two endpoint slots as before and write $K$ for the sum of square roots of remaining block lengths, so $L-2\le K\le L$. Choose $r=-b$ and $\theta=c\min(u,1/K)$ with sufficiently small fixed $c>0$. The calibration error is at most $\epsilon$. Equation (4) of [FEEDBACK](FEEDBACK.md#3-exact-phase-carried-by-the-answers) gives $\mathbb E_q[1-\cos\Phi]\gtrsim\theta^2 K^2$ and $\mathbb E_q\sin\Phi\gtrsim\theta K$. If $uK\ge1$ the first term alone is bounded below. Otherwise, $b u K+u^2K^2$ controls $\epsilon K+u^2K^2$ up to constants. Indeed for $b\ge s$ use $bu\ge\epsilon/2$, and for $b<s$ use $u^2\ge\epsilon/4$ and $K\ge1$. The score is bounded by one and the detector sign can be fixed by averaging. Approximation by actual orbit settings in a finite tree finishes sharpness. The dates are unrestricted as in [the five-level example](FEEDBACK.md). This does not give a time cost for implementing the experiment.

## 6. Evidence and relation to earlier results

[Verification script](verification/symmetry.py) compares direct multiplication with (6) on 252 full trees including both signs and pure endpoint states. The maximum absolute discrepancy was below $6\times10^{-16}$. It also checks the rank, symmetry, and calibration on 29,791 entries at each of four tilts on 15 actual dates, and the normalized score for 180 combinations of imbalance, precision and block size. The latter uses the two-state phase recurrence. Numerical checks are not used to prove the inequalities.

Schur's lemma and its quantitative versions are established tools. Compare [Xu, Renou and Klep](https://arxiv.org/abs/2505.22309) on approximate commutants, [Chen, Mančinska and Volčič](https://arxiv.org/abs/2512.07160) on conjugate alternatives in self-testing, [Maity et al.](https://arxiv.org/abs/2012.07593) and [Das et al.](https://arxiv.org/abs/2110.01041) on temporal tests. The proposed contribution is the use of the *physical* dimension and the largest input eigenvalue to predict all later answer probabilities, including the matching stationary six-level example. The proof here is analytic. The exact real-isometry argument is formalized separately in [ThreeTomography](ModularTime/ThreeTomography.lean).
