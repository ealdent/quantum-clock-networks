# A five-level clock where feedback changes the prediction horizon

This is the lower bound for [the error law](REPEAT.md). The reference is **one** stationary ground-state orbit, independent of accuracy and schedule. For prescribed block lengths $m_j$ write $N=\sum m_j$, $L=\sum\sqrt{m_j}$. For all large $N$ and small $\epsilon$ there is a competitor with triple calibration error at most $\epsilon$ and a policy using these blocks with
$$
           \operatorname{TV}\ \ge\ c_0\min(1,\epsilon L^2)             \tag{1}
$$
for a numerical constant $c_0>0$. All answers count. Both models can have pure, unique ground states and completely resolved energy gaps. With a matched dimension bound the sharp rate becomes $\min(1,\epsilon L)$. Sections 5–6 prove these refinements. No extra measurements or ancillary controls are supplied to the reader.

This is a written proof. The implementation uses a clock with dense phase returns. The lower bound prices tests, with arbitrary real label choices and no upper bound on the clock dates needed. It gives no estimate for a laboratory with a bound on elapsed time.

## 1. One reference and its competing family

The space is $(\mathbb C^2_A\otimes\mathbb C^2_D)\oplus\mathbb C b$ with unit spectator $b$. Use computational bases and Pauli matrices $X,Y,Z$. Let $|+\rangle_D$ be the positive $X$ eigenvector. Write
$$
           g=(|0,+\rangle+b)/\sqrt2,\qquad
           B=(X-Y)/\sqrt2 .
$$
Choose eigenvalue zero on $g$. In the remaining two dimensions of the upper sector $\{|0\rangle\otimes D,b\}$ choose the two equal superpositions, with opposite relative signs, of $(|0,+\rangle-b)/\sqrt2$ and $|0,-\rangle$. Here $|-\rangle$ denotes the negative $X$ eigenvector. In the lower sector $|1\rangle\otimes D$ use the eigenbasis of $B$. Assign four positive rationally independent energies to these four vectors, for example $\sqrt2,\sqrt3,\sqrt5,\sqrt7$.

On $b$ the basic test $P_\theta$ is zero. For the two $Z_D$ values $d=\pm1$ it projects the $A$ qubit onto
$$
       u_{+,d}(\phi)
       =\binom{c_d}{e^{i\phi}s_d},\quad
       c_d=\cos((\alpha+d\theta)/2),\quad
       s_d=\sin((\alpha+d\theta)/2),\qquad \alpha=\pi/2,             \tag{2}
$$
at $\phi=0$. Complete the basis with $u_{-,d}(\phi)=(-s_d,e^{i\phi}c_d)^T$. Use all translates by the fixed Hamiltonian above. At $\theta=0$, $P_0g$ has a component in each energy line. The two upper excited components come from the part of $|0,+\rangle$ perpendicular to $g$, and both lower ones are nonzero because $|+\rangle$ is not a $B$ eigenvector. Thus the reference satisfies the conditions of [the three-test theorem](THREE.md#3-which-clocks-satisfy-the-test) and the uniform finite-anchor condition of the [upper bound](REPEAT.md).

Compare $\theta=0$ to an equal mixture of the $\theta$ and $-\theta$ experiments. Its sign is held fixed for one entire record. Equivalently double the space, use $H\oplus H$, the translated $P_\theta\oplus P_{-\theta}$ and the unit vector $(g,g)/\sqrt2$. All label probabilities through length three differ by at most $C\theta^2$ uniformly. Indeed every factor and its first two $\theta$ derivatives have bounded operator norm, independently of the date. Differentiating the squared norm of a product of at most three factors gives a uniform second derivative bound, and averaging cancels the first derivative. For instance $\|P_\theta'\|,\|P_\theta''\|\le 1/2$ from its Bloch expression, giving $|\Pr''|\le 2(3/2)^2+2(3/2+6/4)=21/2$ and one may take $C=6$.

## 2. Available tests and the policy

Kronecker density on the four-torus gives the following tests in the **closure** of the time translates, simultaneously for both signs of $\theta$.

* Ordinary test at longitude $\phi$: the clock unitary acts as identity on the upper sector and $e^{i\phi}I$ on the lower, giving (2).
* Last test at the same longitude with auxiliary choice $\xi=\pm1$: identity above and $\xi e^{i\phi}B$ below. The two choices differ by an angle of $\pi$.

Only one copy is being queried. These are choices of label, not additional operations. At any finite length the decision tree has finitely many nodes. Approximate each indicated unitary by an actual orbit element sufficiently well to lose less than half the ideal probability gap. This uses continuity of finite products and can also use arbitrarily late positive dates. In particular a tiny target gap only requires more accurate choices. The error bound for the calibration holds on the entire orbit before making these choices.

Spend the first question at longitude zero. Score zero on a first no answer, while continuing the prescribed number of questions. On a yes answer the spectator is gone. Reserve the very last question for the last test above. The remaining blocks have lengths $k_j$ obtained by deleting those two endpoint slots and dropping zeros. Put $K=\sum\sqrt{k_j}$ so $L-2\le K\le L$.

Within a remaining block of length $k$ let $\sigma$ be the sign of the most recent answer **at the start of the block**. Increment the longitude at every step by
$$
                         h=\sigma a/\sqrt k,\qquad a=1/2 .
$$
The sign is never updated inside a block. If the first test lies in the same block, plan as if it passed. The other branch scores zero. Choose the last detector longitude equal to the last ordinary longitude and use an independent fair $\xi$. Both choices can be fixed before the last block. Let $\eta$ be the last ordinary sign. Score
$$
     1_{\{\text{first yes}\}}\,\eta\,\xi\,(2\,1_{\{\text{last yes}\}}-1).
                                                                    \tag{3}
$$
The score is bounded by one in absolute value. At least one **fixed** choice of $\xi$ achieves at least the absolute difference of its two averaged expectations. Thus its randomization costs no extra access.

## 3. Exact phase carried by the answers

Consider first the $+\theta$ sector. Along a path of ordinary signs after the initial success write the unnormalized state before the detector as
$$
       \frac1{\sqrt2}\sum_{d=\pm1} A_d\,u_{\eta,d}(\phi)\otimes |d\rangle .
$$
The amplitudes $A_d$ start at $c_d/\sqrt2$, including the probability of entering the active sector. Each transition multiplies them by the overlap of the new $A$ eigenvector with the previous one. For old sign $s$, the multiplier on staying is
$$
       e^{-ih/2}[\cos(h/2)+is\cos(\alpha+d\theta)\sin(h/2)] .
$$
On flipping it is $-i e^{-ih/2}\sin(\alpha+d\theta)\sin(h/2)$. At $\alpha=\pi/2$ the flip probability
$$
                  q_k=\cos^2\theta\,\sin^2(a/(2\sqrt k))
                  \le a^2/(4k)
$$
is independent of $d$, the old sign and the direction of turning. The two amplitudes thus have a common path weight up to their initial factors. Conditional on the initial yes, the flips are independent with these probabilities, including across feedback boundaries. Write $\mathbb E_q$ for this distribution. The initial yes probability is always $1/4$.

For a stay, the phase of $\bar A_+ A_-$ gains
$$
               s\sigma\,\beta_k,\qquad
               \beta_k=2\arctan(\sin\theta\,\tan(a/(2\sqrt k))).
$$
For a flip the gain is zero. Denote the resulting sum by $\Phi$. For $0<\theta\le1/4$ there are absolute $c_1,c_2>0$ with $c_1\theta/\sqrt k\le\beta_k\le c_2\theta/\sqrt k$. In each block the chance of even one flip is at most $a^2/4$. If there is none, every stay has sign $s\sigma=1$. Even the worst alternative gives a contribution at least $-k\beta_k$. Hence
$$
        |\Phi|\le c_2\theta K,\qquad
        \mathbb E_q\Phi\ge (1-a^2/2)c_1\theta K.                    \tag{4}
$$
The block-start answer is the reason the mean phases add. For $\theta K$ small enough that $|\Phi|\le1$, the inequality $1-\cos x\ge x^2/4$ there and Jensen give $1-\mathbb E_q\cos\Phi\ge c_3\theta^2 K^2$.

## 4. Reading it with one last test

Averaging the signed detector over $\xi$ removes its diagonal blocks. At longitude $\phi$ its upper-right block is $e^{-i\phi}\cos\theta\,B$ and the other is its adjoint. The equal mixture over the two tilts exchanges the two $d$ amplitudes and conjugates the relative amplitude. The diagonal of $B$ is zero. For the off-diagonal part, multiplying by $\eta$ leaves the factor
$$
      c_+s_-+c_-s_+=\sin\alpha=1
$$
for either previous sign. For every path the expected contribution to (3) is therefore $(\cos\theta/\sqrt2)\,\operatorname{Re}(\bar A_+ A_-)$. Summing over paths, since $c_+c_-=\cos\theta/2$,
$$
       \boxed{\quad \mathbb E_\theta[\text{score}]
                  = \frac{\cos^2\theta}{4\sqrt2}\,\mathbb E_q\cos\Phi .\quad} \tag{5}
$$
At zero tilt this is $1/(4\sqrt2)$. No survival conditioning or uncounted discards enter (5). Together (4)–(5) give total variation at least $c_4\theta^2 K^2$ for $\theta K$ sufficiently small. Take
$\theta=\min\{\sqrt{\epsilon/6},1/4,c_5/K\}$ with fixed small $c_5>0$. For large $N$, $K\ge L/2$. Allowing the finite density approximation proves (1).

**Consequences.** One reference, and even one sequence of alternatives at $\theta=\tau/N$ for small fixed $\tau>0$, suffice to separate two access models. The calibration errors are $O(N^{-2})$. The [upper bound](REPEAT.md) implies **every** schedule chosen in advance has total variation $O(1/N)$, yet a reader allowed to use the last answer has a gap bounded below independently of $N$. Keeping the same Hamiltonian in the doubled representation for the reference and competitor is possible by doubling the zero-tilt model too.

The direct-sum version serves to compute the gap. A different generator retains it with a unique source.

## 5. Retaining a simple ground and distinct energy gaps

Let $R$ be the real two-by-two Hadamard on the copy index. The preceding mixture is the same as preparing $(g,0)$ and using, at the origin,
$$
       Q_\theta=R(P_\theta\oplus P_{-\theta})R^*
              =\frac12\begin{pmatrix}
               P_\theta+P_{-\theta}&P_\theta-P_{-\theta}\\
               P_\theta-P_{-\theta}&P_\theta+P_{-\theta}
                \end{pmatrix}.
$$
Under $H\oplus H$ this is just a fixed change of basis. Now **replace the second Hamiltonian** by a positive one $J$ with eigenvalues $\sqrt{11},\sqrt{13},\sqrt{17},\sqrt{19},\sqrt{23}$ in the same five-dimensional eigenbasis. Use $H\oplus J$ on the competitor. The nine positive energies are rationally independent, so even all positive pairwise gaps are distinct. The stationary vector $(g,0)$ is the unique ground. At $\theta=0$ every record agrees with the reference because only the first block is reached.

The uniform calibration bound survives. The unitary $I\oplus(-I)$ sends $Q_\theta$ to $Q_{-\theta}$, fixes the preparation and commutes with this new generator. Every probability is even. The same second derivative bound applies. By joint phase density one can approximate **the same chosen unitary in both blocks** at every node of the policy. At those target phases the full computation in sections 2–4 is exact. Taking finite approximations proves the lower bound with the unique ground. This argument works for every fixed finite $N$ before taking the scaling limit.

If the rival is also required to satisfy the qualitative visibility condition, reserve half the calibration and score budgets and make an arbitrarily small generic unitary conjugation of $Q_\theta$ at the origin. Every component of $Q_\theta(g,0)$ can then be made nonzero by the analytic argument in [section 3 of the exact theorem](THREE.md#3-which-clocks-satisfy-the-test). The calibration errors change uniformly by at most six times the operator-norm change by telescoping products. The finite policy score is continuous. This gives visibility in both systems. It does not give a uniform lower bound on the quality of the competing frame as $\epsilon\to0$.

## 6. Matched dimension changes the answer

Suppose the competitor with a pure source has Hilbert dimension no larger than the fixed reference. The small-error Gram construction in [the upper proof](REPEAT.md#2-a-linear-bound-on-the-inferred-compression) produces an isometry on the entire real reference space. Thus the dimensions must coincide and $W$ is onto. No leakage is possible. In (5) of that proof,
$$
              \|Z_i\|_2=\|W^*Z_i\|_2\le 2\sqrt d\,\kappa
$$
directly. The first-moment-in-length argument, i.e. the first inequality of (5) with this smaller single-step bound, yields a stacked amplitude error at most $2\sqrt{dm}\,\kappa$ for a fixed block. Telescoping the adaptive blocks gives total variation at most $C\epsilon L$. No fourth-moment bound is needed in this case. A dimension bound on a mixed system before purification is a different promise.

For sharpness take **just the $+\theta$ model**, with the original dimension, spectrum, ground and rank. The visibility condition remains true, uniformly for small $\theta$, by continuity on a finite frame. The calibration error is at most $3|\theta|$ by the first derivative estimate. Without averaging the two tilts, the factor $B_{12}=(1+i)/\sqrt2$ gives the exact expectation
$$
                \frac{\cos^2\theta}{4\sqrt2}
                  \,\mathbb E_q[\cos\Phi-\sin\Phi].
$$
For small positive $\theta K$, equation (4) and
$|\sin x-x|\le |x|^3/6$ give $\mathbb E_q\sin\Phi\ge c_6\theta K$. The change from zero tilt is at least a constant times $\theta K$. Taking $\theta=\min(\epsilon/3,c_7/K)$ proves the sharp order $\min(1,\epsilon L)$. Thus the same reference exhibits four different horizons.

| Rival promise | Fixed calendar | Choice after each answer |
|---|---|---|
| Extra levels allowed | $o(1/\epsilon)$ | $o(1/\sqrt\epsilon)$ |
| At most the same dimension, pure input | $o(1/\epsilon^2)$ | $o(1/\epsilon)$ |

Each entry concerns a guarantee tending to zero. A bound on the number of energy levels that are actually occupied **before** interrogation is of little help. All these ground preparations occupy a single energy.

The answer with a dimension bound on a **mixed** source depends on a symmetry of the questions. See [SYMMETRY](SYMMETRY.md) for the criterion, the crossover in the largest eigenvalue and a sharp six-level example.

## 7. What is being added and how it was checked

A benefit of adaptive queries is known in channel discrimination. [Harrow et al.](https://arxiv.org/abs/0909.0256) give a perfect adaptive example. [Huang et al.](https://arxiv.org/abs/2511.10832) study discrimination and estimation complexity, and [Sieniawski and Demkowicz-Dobrzański](https://arxiv.org/abs/2510.15506) develop adaptive optimization methods. [Eid and Quintino](https://arxiv.org/abs/2602.12258) and [Liu et al.](https://arxiv.org/abs/2602.22126) consider the power of access to states after measurement. [Burgarth et al.](https://arxiv.org/abs/1305.6433) obtain geometric gates using repeated projections. [Mentesoglu et al.](https://arxiv.org/abs/2605.00287) use sequential measurements for displacement estimation with an auxiliary qubit. These precedents matter for priority. The research target here is the **sharp dependence on the block schedule starting from a uniform short-record error**, using only a single orbit of binary tests, ordinary answers and a fixed source. The conditional phase memory is inside the system being tested. The reader never accesses it directly.

[Verification script](verification/feedback.py) compares 70 full-tree cases against the phase recurrence, with worst discrepancy below $5\times10^{-15}$. It checks 280 additional reduced cases, including uneven blocks, and compares 24,389 calibration entries on 14 actual dates at each of three tilts. The calibration check and the closure calculation answer different questions. Only the density proof above turns ideal schedules into finite choices of actual dates. See also [the search record](CONSENSUS.md#c407).
