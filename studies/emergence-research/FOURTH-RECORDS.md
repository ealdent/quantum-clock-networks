# How long does a static reconstruction predict ordered records?

Can two clocks have the same static data, nearly determine a single time evolution, yet give decisively different sequences of outcomes? **Yes, even in four complex dimensions.** The rate depends on whether the observer can change the questions in response to earlier answers.

Use the rank-one defect test of [HIDDEN-LINE](HIDDEN-LINE.md). Write
$$
              \delta=1-d_0,\qquad
 d_0=\inf_{\lambda\ \text{finite probability}}
                    \sum_{s,t}\lambda_s\lambda_t (h_s,h_t).
$$
This is observable from static moments through degree four in the model. The data are exact throughout. Small $\delta$ describes a physically small component of the recovered hidden directions that varies with the reading. It is **not** a measurement error or an assumed bound on the Hamiltonian.

## 1. Rate theorem

Compare two realizations with the same static data through degree four. Run one sequence of binary Lüders measurements on a freshly prepared system, without a reset, intervening gates or an auxiliary system for the reader. Write $N$ for the number of questions. In the second row below, the reader selects a block of $m_j$ labels using previous blocks' answers. They read out all results in every block. Set $L=\sum_j\sqrt{m_j}$, $N=\sum_j m_j$.

| What is predicted | Worst possible difference |
|---|---:|
| Probability of a specified string of $N$ answers | $\Theta(\min(1,(N-2)\delta))$ for $N\ge 3$ |
| Probability of any event in the record, with prescribed block lengths | $\Theta(\min(1,L^2\delta))$ for $N\ge 3$ |
| Any event, all settings chosen in advance | $\Theta(\min(1,N\delta))$ |
| Any event, full feedback | $\Theta(\min(1,N^2\delta))$ |

Here worst case means a supremum over admissible static data at the stated $\delta$, over agreeing devices, and over schedules or policies and events. Constants are universal. The first two answers always have the same joint distribution. Choosing the worst event gives total variation. Earlier stopping can be padded with ignored tests. The first row is unaffected by feedback since along a specified branch the settings are fixed.

The upper bounds hold more generally with the given real compression, defect factors and hidden diameter bounds alone. No dimension enters the constants. The lower bounds for the rates may use arbitrarily high frequencies. **There is a separate fixed example with the same four levels up to the sign of a single energy, independent of accuracy and block size, for the full feedback separation.** As $\delta\downarrow0$, a policy with $O(1/\sqrt{\delta})$ questions in that example has total variation tending to one. Every fixed schedule of the same length has total variation tending to zero. See section 6.

This distinguishes reconstructing a signed spectrum and predicting a long experience of an apparatus. The first-vector energy distribution agrees exactly in the examples. The ordering and the amount of feedback available to a reader are additional physical assumptions. The theorem does not derive the reader's intervention times from the static state.

## 2. A direct bound on one answer string

Here and in the proof of the upper bound for feedback, use real Hilbert spaces, even for complex models. Let $i$ be any anchor. Each local projection on $K+\mathbb R h_j$ has the same known coordinates in both models by [equation (2)](HIDDEN-LINE.md#2-a-real-projection-with-one-additional-coordinate), after translating $A,b$. On the **fixed** space $S=K+\mathbb R h_i$, form the ideal experiment by replacing $h_j$ by $h_i$ in these coordinates. It has the same probabilities for both models, whether or not it has a clock interpretation. Put $\epsilon=2\sqrt{\delta}$. The midpoint of $h_i,h_j$ has squared norm at least $1-\delta$, so $\|h_i-h_j\|\le\epsilon$.

Write $P$ for the actual outcome projection, either answer, and $B$ for the ideal. Let $U$ be the reflection interchanging $h_i,h_j$ and fixing the orthogonal complement of their difference, or the identity if they coincide. Extend $B$ to the whole space as $UPU$. On $S$, $D=I-U$ acts by taking just the last coordinate times $h_i-h_j$. Thus $\|D|_S\|\le\epsilon$. The identities
$$
 \begin{split}
 P-B&=PD(I-B)-(I-P)DB,\\
 P-B&=DBD-DB-BD,\qquad D^2=2D
 \end{split}
$$
give, on $S$,
$$
 \|(P-B)y\|\le\epsilon\|y\|,\qquad
 |(x,(P-B)y)|\le 2\epsilon^2\|x\|\|y\| .                         \tag{1}
$$
For the first, square and use orthogonality. For the second, use $2(x,Dy)=(Dx,Dy)$ on the last two terms. In particular, reaching the missing part of the state costs one small factor. Having it contribute to a probability costs another.

Here is a direct proof with an explicit constant, also checked in Lean. Start both paths at the same unit or shorter vector in $S$. At one step write $x,y$ for the actual and ideal incoming vectors, $r=x-y$, and $z\in S$ for a backward ideal vector at the output with $\|z\|\le1$. Put
$$
 u=\|r-Pr\|,\quad a=\|y-By\|,\quad b=\|z-Bz\|,\quad r'=Px-By .
$$
Then
$$
 \begin{split}
 \|r'\|^2 &\le\|r\|^2-u^2+\epsilon^2+2\epsilon\|r\|a,\\
 |(r',z)| &\le |(r,Bz)|+2\epsilon^2+\epsilon u+\epsilon\|r\|b.
 \end{split}                                                       \tag{2}
$$
Indeed $(Pr,(P-B)y)=(r,P(I-B)y)$ and $P(I-B)y=(P-B)(I-B)y$. In the second line split the cross term with $r$ into its $P$ and $I-P$ parts.

For a string of $n$ further answers and $k$ still to go, define
$$
 C_k(x,y,z)=2n|(x-y,z)|+(n+k)\|x-y\|^2+
              n^2\epsilon^2(8\|y\|^2-2\|z\|^2).
$$
Completing squares in (2) gives
$$
 C_k(Px,By,z)\le C_{k+1}(x,y,Bz)+7n\epsilon^2.
$$
One can use $(u-\epsilon)^2$, $(\|r\|-4n\epsilon a)^2$ and $(\|r\|-2n\epsilon b)^2$. Sum with $z$ propagated backwards from the final ideal vector. The initial discrepancy is zero. The absolute difference of final squared norms is at most $15n\epsilon^2$ by expansion in $r'$.

Choose the anchor to be the second label and start the comparison **after** its answer. At this point the two actual states already have identical coordinates in their respective fixed spaces, because the first answer put the state in $K$. Hence for the two actual clocks
$$
       |\Pr_1(w)-\Pr_2(w)|\le 120 (N-2)\delta,\qquad N\ge2 .       \tag{3}
$$
The numerical constant is not claimed sharp. [LineStable](ModularTime/LineStable.lean) proves this bound. The argument through (2) and the summation are in [LineMotion](ModularTime/LineMotion.lean), [LinePotential](ModularTime/LinePotential.lean) and [LineRun](ModularTime/LineRun.lean).

## 3. Dimension-independent control of the whole distribution

Use the proof of [REPEAT, sections 3–4](REPEAT.md#3-one-fixed-block), with the isometry $W$ the inclusion of $S$ into the actual space. The only appearances of the dimension there are in bounding the Hilbert–Schmidt norms of the initial increments. Here $D|_S$ has **rank at most one** and Hilbert–Schmidt norm at most $\epsilon$. The first identity in section 2 gives $\|(P-B)W\|_{\rm HS}\le\epsilon$ after summing over an orthonormal basis of $S$. The second gives $\|W^*(P-B)W\|_{\rm HS}\le2\epsilon^2$ using $D^2=2D$ and $\|AB\|_{\rm HS}\le\|A\|_{\rm HS}\|B\|$. Thus the reflection increments of that proof satisfy
$$
           \|Z_j\|_{\rm HS}\le 2\epsilon,\qquad
           \|W^*Z_j\|_{\rm HS}\le 4\epsilon^2.
$$
In (5)–(9) there one may conservatively use $d\kappa=2\epsilon^2$ throughout, taking $\epsilon\le1$ since the other case is trivial. With a non-unit weight on the compressed term, the diagonal estimate in the second martingale sum uses the directly displayed $4\epsilon^2$. This proves $O(\epsilon^2 L^2)$ for each model versus the ideal. The comparison ideal must use a **single anchor** throughout all branches, which can be chosen before any observations. Common randomization does not enlarge the bound.


## 4. Two four-level clocks

Fix $\theta\in[0,\pi/2]$ with $s=\sin\theta=\sqrt{\delta}$, $c=\cos\theta$. Use an orthonormal basis $g,e_+,e_-,z$ with energies $0,1,-1,\ell$, for a nonzero signed integer $\ell$. Set
$$
 a=\cos(\theta/2),\quad b=\sin(\theta/2),\quad
 x=a e_++b e_-,\quad y=i(b e_+-a e_-),\quad j=i(a e_+-b e_-).
$$
At each time $t$ use the translates of these vectors by $U_t=\exp(-itH)$. For answer $\sigma=\pm1$ take the rank-two subspace with orthonormal basis
$$
          u_\sigma=(g+\sigma x)/\sqrt2,\qquad
          w_\sigma=(\sigma y+z)/\sqrt2 .                          \tag{4}
$$
The questions are the translates of the projection onto the plus space. Their first vectors are $(g+x_t)/2$, so the label space is an entire circle with no coincidences. Here $K=\operatorname{span}_{\mathbb R}(g,x,j)$, $j=icx+sy$, and $x_t=x\cos t-j\sin t$. At zero
$$
 Pg=Px=(g+x)/2,\qquad Pj=(j+h)/2,\qquad h=icg+s z .
$$
Consequently $A-A^2=jj^\top/4$ in real coordinates, $A$ is unique by (8) in [ORIGIN](ORIGIN.md), and
$$
                    d(t)=1-\delta+\delta\cos(\ell t).
$$
All moments through four of **every real linear combination** agree for $\ell$ and $-\ell$ by (7) in [HIDDEN-LINE](HIDDEN-LINE.md). Both generators have a simple occupied level. Both clocks have the same signed visible spectrum. The excitation revealed by the first answer has weights $(1+c)/2,(1-c)/2$ conditional on leaving the occupied line. A comparison that expects the full preparation to be a ground state would exclude these examples.

Let $r=\sigma\mu$ be the product of the new sign and the preceding sign and let $t$ now denote the increment of the label. In bases (4) the transition matrix is
$$
 M_r(t,Z)=\frac12
 \begin{pmatrix}
  1+rA & -r s\sin t\\
  r s\sin t & Z+r\overline A
 \end{pmatrix},
 \qquad A=\cos t+ic\sin t,\quad Z=e^{i\ell t}.                    \tag{5}
$$
This follows by taking inner products of the new basis vectors with the old. The first sign is fair and leaves the two coordinates $(1,0)^\top$ after normalization, whichever answer occurs. From then on keep the **unnormalized** coordinates for each branch. The two matrices (5) stack to an isometry. The squared norms give all probabilities.

In a proof that takes the worst case over $\ell>0$, one may prescribe $t$ and $Z$ independently at each step and use $\bar Z$ for the negative clock. For a finite policy tree and fixed $\theta$, take $\ell$ arbitrarily large and adjust each increment by at most $\pi/\ell$ to attain its target phase. The finite probabilities converge by continuity. Both clocks agree through degree four exactly at every finite $\ell$. Increments can be made positive by adding full periods. This limiting freedom will only be needed for the arbitrary-block lower bound. Section 6 instead keeps the energies fixed.

## 5. One string can cost order $N\delta$

Let $n=N-2\ge1$. First consider $n\ge4096$ and $0<\delta\le1/4096$. Take
$$
 M=\max(\sqrt n,n\sqrt{\delta}),\qquad
 R\ \text{odd in }[8\pi M,16\pi M],\qquad t=2\pi/R,\quad |\ell|=R+2 .
$$
Ask the first question at zero, the next $n$ at increments $t$, then the last at increment $\pi$. Record all pluses. At the last increment $M_+$ is $\operatorname{diag}(0,-1)$ for either clock. The probability is half the squared modulus of entry $(2,1)$ in
$$
 \begin{pmatrix}\alpha&-u\\u&d_\pm\end{pmatrix}^{\!n},\quad
 \alpha=(1+A)/2,\quad u=s\sin t/2,\quad
 d_\pm=(\overline A+e^{\pm2it})/2 .
$$
The contribution with one off-diagonal factor is $u\sum_{j=0}^{n-1}\alpha^{n-1-j}d_\pm^j$. All terms with at least three changes have total modulus at most $(nu)^3 e^{nu}/6$ by the binomial bound, since both diagonal moduli are at most one.

For the positive clock,
$$
 |d_+-\alpha|\le 2t^2+\delta t,\qquad |\alpha|\ge1-t^2/2.
$$
The first bound uses $d_+-\alpha=-\sin^2t+i\sin t(\cos t-c)$. Compare the sum to $n\alpha^{n-1}$ by telescoping each power. Its modulus divided by $n$ is at least $1-3nt^2/2-n\delta t/2>0.90$. For the negative clock,
$$
 |\alpha-d_-|\ge\sin t(c+\cos t),\qquad
 \left|\sum_{j=0}^{n-1}\alpha^{n-1-j}d_-^j\right|
        \le 2/|\alpha-d_-| < n/4.
$$
Indeed $1/(8M)\le t\le1/(4M)$, $nt\ge8$, $nt^2\le1/16$, $n\delta t\le1/256$ and $\sin t\ge (31/32)t$ here. Since $nu\le1/8$ and $nu\ge\min(\sqrt{n\delta},1)/32$, the positive entry has modulus at least $7nu/8$ and the negative at most $3nu/8$. This gives a gap at least $\min(1,n\delta)/4096$.

For the remaining parameters one may use a simpler five-dimensional experiment. Replace $z$ in (4) by the equal superposition of levels $5,-5$. Use either zero or identity as the extension of the plus projection on the one remaining dimension, and translate. Their $d$ is identical. At $\pi/2,0,\pi/2$ the all-plus probability gap is $\delta/16$ by (13) in [HIDDEN-LINE](HIDDEN-LINE.md), since $(j/2,v_{\pi/2})=-1/4$ and the residual normalized overlap vanishes. Repeated plus tests at the last label cost no further probability. This proves the first row uniformly and supplies the lower bound for all fixed schedules in the minimax sense. When $\delta=0$ every gap is zero by (3).


## 6. A fixed four-level separation

Use (4) with $\ell=\pm 6$ for the entire family. Both fit in a common energy window $[-6,6]$. The two clocks agree on more than required. They agree on the real parts of **all ordered moments through length five**. In particular every three-answer experiment, with any choices of settings, agrees exactly. They therefore also agree on static moments through degree five and on the signed spectrum seen by the first question.

To check this, use the real subspace
$$
             F=K+\mathbb R ig+\operatorname{span}_{\mathbb R}(z,iz).
$$
Identify the two copies by conjugating just the coefficient of $z$. Every vector reached in two applications is in $F$, with identical coordinates, by the formula for $Pj$ and its translates. The real compression of every $P_t$ to $F$ agrees. On $K$ this follows directly. On $ig$, the image $i(g+x_t)/2$ is independent of the sign of $\ell$. On the real plane of $z$ the compression **to that plane** is half the identity. All remaining entries follow by real symmetry. Split a word about its middle letter or between the middle two. This proves the assertion. The corresponding complex moments can differ. The state preparation is an excited eigenstate, an important qualification when comparing to results on ground clocks.

At four questions the agreement ends. For four plus answers at successive increments $\pi/4$ the probability for $+6$ minus that for $-6$ is $\sqrt2\,c\delta/64$ by (5), including the first answer. For $0<\delta<1$ this is nonzero. This is a difference on a survival string even though every triple agrees. One cannot remove it by reflecting the circle, because (5) conjugates under simultaneous negation of all increments for each clock separately.

### An explicit feedback experiment

The first label is zero. Keep both outcomes. Each cycle has four increments.

1. Use $\pi/3$ and $2\pi/3$. Denote the two relative signs in (5) by $r_1,r_2$.
2. Set $q=-r_1r_2$. Use $q\pi/4$ followed by $-\pi/4$.

At the end of each cycle store the two-coordinate density matrix in the basis of the current answer and average across branches. This is a calculation with the observed probabilities, not an extra operation. The next cycle depends only on relative signs. To see the accumulation, write a unit-trace matrix as $(I+X\sigma_x+Y\sigma_y+Z_b\sigma_z)/2$ with the usual Pauli matrices. Use $Z_b$ to distinguish this coordinate from the phase $Z$ in (5). Initially the coordinates are $(0,0,1)$. In a cycle, sum $M\rho M^*$ over all relative signs, using the product of four matrices (5) for $M$ with the specified dependence on the first two signs. This gives unital channels. Their Bloch matrices satisfy
$$
 \begin{split}
 T_+(\theta)&=I+\frac{3\theta}{8}
    \begin{pmatrix}0&0&0\\0&0&1\\0&-1&0\end{pmatrix}+O(\theta^2),\\
 T_-(\theta)&=\begin{pmatrix}0&0&0\\0&0&0\\0&0&1\end{pmatrix}
    +\theta\begin{pmatrix}0&0&-1/2\\0&0&-1/2\\-1/2&-7/8&0\end{pmatrix}
    +O(\theta^2).
 \end{split}                                                       \tag{6}
$$
These are Taylor expansions of fixed finite products. For instance the $(Y,Z_b)$ entry of $T_+$ is $-s(3c^3-3c^2-2c-4)/16$. The $(Z_b,Z_b)$ entries are $(3c^4\mp3c^3+8c^2\pm3c+5)/16$. Section 7 gives another way to calculate the phase accumulation. The exact symbolic check below uses the measured-branch sum itself.

Take $k=\lfloor8\pi/(3\theta)\rfloor$ cycles. For the positive clock the powers converge to a half turn by (6), so $Z_b\to-1$. For the negative clock, after each cycle both transverse components are $O(\theta)$ uniformly since the Bloch vector has norm at most one. Consequently $Z_b$ changes by at most $O(\theta^2)$ per cycle and tends to $+1$ at the end. These are limits of unconditional states in the answer-dependent coordinates. No rare path has been postselected.

To read this out, use one more increment $\pi/6$ and ask whether the sign repeats. At $\theta=0$ its two probabilities on the two coordinate axes are $(2+\sqrt3)/4$ and $(2-\sqrt3)/4$, because $Z=-1$. Thus a **single event has limiting probability gap $\sqrt3/2$**. To approach one, repeat the probe $\lceil\theta^{-1/2}\rceil$ times and use a majority. At zero coupling both coordinate axes are preserved and the relative signs have the indicated independent Bernoulli laws conditional on the axis. The error tends to zero by the law of large numbers. For nonzero $\theta$, replacing the probe operations by the zero-coupling ones changes the norm of the stacked amplitude vector by $O(\theta\lceil\theta^{-1/2}\rceil)$ by telescoping isometries. The initial probe states converge to the axes, so the total error tends to zero. This proves the stated total variation separation in $O(1/\sqrt{\delta})$ questions.

### The fixed-schedule scale for the same pair

Use the first question, $m$ increments of $\pi/4$ and one final probe at $\pi/6$. The middle results need only be kept to know the sign preceding the probe. In the same coordinates, averaging a middle step gives the matrix
$$
 D_\pm=\frac12\begin{pmatrix}
  0&c\pm1&s\\
 -(c\pm1)&s^2&-sc\\
 -s&-sc&1+c^2
 \end{pmatrix}.
$$
Indeed the sum over (5) is the mean of two unitary conjugations, by $\operatorname{diag}(1,Z)$ and by the coefficient of $r$ in $2M_r$. At zero, the transverse block is respectively a quarter turn and zero. In each case the eigenvalue $1$ is simple and isolated. Its continuations are
$$
              \lambda_+=1-\delta/4+O(\delta^2),\qquad
              \lambda_-=1-\delta/2+O(\delta^2).
$$
To obtain these coefficients, let $B$ be the transverse block at zero and use $u=(1,-1)^\top/2$, $v=(-1,-1)^\top/2$. The correction to $1-\delta/2$ is $\delta v^\top(I-B)^{-1}u$ by the two-block eigenvalue equation. Changing the sign of $s$ is conjugation by $\operatorname{diag}(-1,-1,1)$, hence the expansion is even. The initial third axis projects onto the continuing eigenspace with error $O(s)$ by finite-dimensional perturbation of a simple eigenvalue. Since the powers are contractions this error remains $O(s)$ for any $m$.

For $m\delta\to u_0>0$, the final repeat probability gap tends to
$$
          \frac{\sqrt3}{4}\big(e^{-u_0/4}-e^{-u_0/2}\big).
$$
Its maximum for this simple policy is $\sqrt3/16$ at $u_0=4\log 2$. In combination with section 3 this proves the fixed-schedule scale $1/\delta$ for constant advantage on these **same** clocks. The calibration, bandwidth, preparations and measurement ranks have been held fixed across the two policies at each $\theta$.


## 7. Matching arbitrary feedback intervals

We give the details because it is possible for a scheme with the right fully adaptive and nonadaptive limits to miss the intermediate rates. We use the phase approximation following (5). The phases below are for the positive clock. The negative clock has their conjugates.

### One contribution and its correction

One active block spends $2k$ questions, $k\ge1$, on repeated pairs with $t=1/\sqrt{k}$. The first step of a pair uses $(t,1)$ and the second $(-t/2,e^{it})$, where each tuple specifies increment and phase. Let $q$ be the product of the **first** relative signs of the $k$ pairs. In a following block use two correction steps,
$$
             (q\pi/4,-iq),\qquad (-\pi/4,i).
$$
All other steps allocated to these blocks may just repeat the current setting. Only the choice of the correction requires feedback.

At $\theta=0$, the two diagonal entries in (5) are $\alpha_r=(1+r e^{it})/2$ and $\beta_r=(Z+r e^{-it})/2$. For both types of positive-clock phase used here, they have the same modulus. Set $D=\beta_r/\alpha_r$ on outcomes of positive probability. With $Z=1$ one has $D=r e^{-it}$. With $Z=e^{-2it}$ one has $D=e^{-2it}$ independently of $r$. The relative phase of one pair is its first sign. The two corrections together have phase $q$. Thus on every path the final relative phase is one. In contrast, for the negative clock the final fixed correction alone kills the off-diagonal entry of any density at zero. Indeed the multiplier on the lower-left entry of the averaged step is $(Z+e^{-2it})/2$, zero there. The preceding operations preserve the coordinate populations at zero. Thus each whole corrected block at zero dephases the negative clock in the two-coordinate basis.

### First derivative of a positive block

Differentiate in $\theta$ at zero, starting on the first coordinate. Normalize each path by its scalar zero-coupling first-coordinate amplitude. At one step the derivative entering the second coordinate is
$$
               \eta_r=r\sin t/(1+r e^{it}).
$$
All increments here have both outcomes of positive probability. The expected derivative in the frame before the step uses $|\alpha_r|^2$ as probabilities. Direct summation gives
$$
 \mathbb E[\bar D\eta_r]=\frac{\sin t\,e^{it}}2,\qquad
 \mathbb E\bar D=
 \begin{cases}
  \cos t\,e^{it}& Z=1,\\
  e^{2it}& Z=e^{-2it}.
 \end{cases}
$$
The contribution to the final normalized derivative is $\bar D\eta_r$ multiplied by the conjugate of the accumulated phase **before** the step, since the phase product at the end equals one. For the second type of step the conditional expectation is $(\mathbb E\bar D-1)/(4i)$. This part telescopes over all steps, including the sign-dependent correction. For the first type of step the conditional expectation is twice as large, leaving a net extra $(\cos t\,e^{it}-1)/(4i)$. The accumulated phase before pair $j+1$ has expectation $\cos^j t$. Hence the component of the derivative along the zero-coupling record amplitudes is
$$
         A_k=\frac{\sin t\,e^{it}}4
                        \sum_{j=0}^{k-1}\cos^j t,\qquad
         \operatorname{Re}A_k\ge\sqrt k/32 .                       \tag{7}
$$
Indeed $\sin t\ge t/2$, $\cos t\ge1/2$, and $(1-1/(2k))^{k-1}\ge1/2$.

### Controlling the rest of the expansion

The two matrices (5) stacked over outcomes have operator norm one. Their first and second derivatives have norm at most $|\sin t|$ directly from (5). This remains so for direct sums across earlier answers that determine the next choice of setting. For a corrected block the sum of those bounds is at most $4\sqrt k$. By differentiating the isometry product, its first derivative has norm at most $4\sqrt k$ and its second at most $20k$. The same bounds with $\sqrt k$ replaced by $K_*=\sum\sqrt k$ hold across all used blocks.

For the positive clock the derivative contributions (7) add, because all corrected blocks return the two coordinates to the same phase on every path at zero. Project the stack of second coordinates onto the unit vector of zero-coupling record amplitudes. Taylor's theorem gives a second-coordinate norm at least
$$
                   \theta K_*/32 - 10\theta^2K_*^2 .
$$
For $\theta K_*\le1/640$ this is at least $\theta K_*/64$.

For the negative clock consider the averaged density after each corrected block. Its off-diagonal entry is $O(\theta\sqrt k)$, uniformly in the incoming density. This follows by the first derivative bound, since the output at zero is diagonal. For a diagonal input the change in second population is $O(\theta^2 k)$, by the squared norm of the transition from either coordinate to the other. For an off-diagonal entry $b$ the contribution to the population change is $O(|b|\theta\sqrt k)$, by the derivative bound and the fact that this contribution vanishes at zero. These estimates use isometry norms and Cauchy–Schwarz, so there is no factor for the number of histories. Summing and using $2\sqrt{k_j k_{j-1}}\le k_j+k_{j-1}$ gives second population $O(\theta^2\sum k)\le C\theta^2N$. The constants are absolute. Use the final setting $(\pi,-1)$ from (5) and record whether the sign repeats. This event has probability equal to the second population for either clock at every $\theta$.

### Fitting the given blocks

The cases $N\delta$ bounded below by an absolute positive constant, or $L/\sqrt N$ bounded above by an absolute constant, already follow from section 5 by adjusting the universal prefactor. Thus we can take $\theta\sqrt N$ sufficiently small and $L/\sqrt N$ sufficiently large, in that order with constants chosen as follows.

Reserve the first and last questions. Merge remaining consecutive blocks greedily until each group has length at least two. This combines at most two positive lengths at a time. Drop a possible remaining singleton. The sum of square roots of the group lengths is at least $(L-3)/\sqrt2$. Select either the odd or the even groups, whichever has the larger sum after the last group is excluded. Use each selected group of size $m$ as active with $k=\lfloor m/2\rfloor\ge m/3$ and its successor for the correction. Merging just ignores feedback opportunities. The available sum of $\sqrt k$ is then at least $a_0 L$ for an absolute $a_0>0$ when $L/\sqrt N$ is sufficiently large, since the excluded group costs at most $\sqrt N$.

Use all selected groups until adding one more would exceed $\theta K_*=1/640$ or all are used. If truncated, $\theta K_*\ge1/1280$ as soon as $\theta\sqrt N\le1/1280$. Otherwise $K_*\ge a_0L$. In the truncated case choose the threshold on $\theta\sqrt N$ small enough that $C\theta^2N$ is at most half $(1/(1280\cdot64))^2$. In the other case choose the threshold on $L/\sqrt N$ large enough that $C N\le(a_0L/64)^2/2$. Subtracting the two event probabilities proves the lower bound since $\sqrt{\delta}\le\theta\le(\pi/2)\sqrt{\delta}$. The limiting phases can be approximated closely enough to retain half the positive gap. This completes the rate theorem.

## 8. Priority and limits

* [Unitary holonomies by direct degenerate projections](https://arxiv.org/abs/1402.1104) already treats finite projection sequences that produce nontrivial unitary evolution within degenerate subspaces. [Non-Abelian phases from quantum Zeno dynamics](https://arxiv.org/abs/1305.6433) and the experiment on [measurement control of a qubit](https://arxiv.org/abs/1706.08577) also precede this construction. No general claim about the novelty of steering by measurement or geometric phases is intended.
* [Puchała et al.](https://arxiv.org/abs/1810.05122) study discrimination of von Neumann measurements under different resources. [Eid and Quintino](https://arxiv.org/abs/2602.12258) study the additional power of post-measurement states. [Sugiura et al.](https://arxiv.org/abs/2304.02053) show a sequential advantage for a hidden channel with a controllable subsystem. [Markov-generated states and monitored environments](https://arxiv.org/abs/1403.0116) and [sequential sensing without resets](https://arxiv.org/abs/2308.03370) give relevant metrological precedents. Our statements compare total variation under two particular clock realizations sharing static and short ordered data. No unknown phase is assumed locally unbiased or estimated by a Fisher-information bound.
* The local [REPEAT](REPEAT.md) and [FEEDBACK](FEEDBACK.md) arguments already give the same powers of block lengths under **approximate sequential calibration** to a fixed reference. Here the calibration is exactly equal, the small parameter is identified from a static tensor, and the upper constants are independent of dimension. The examples in sections 4 and 6, the uniform theorem for these inputs, and the distinction between one record and an event are candidate extensions. These comparisons do not establish priority.


## 9. Checks

[The reproduction script](verification/fourth_records.py) sums the sign-dependent channels symbolically and checks the coefficients used in (6) and the eigenvalue shifts. It separately builds the physical projections, checks the transition basis, compares all real words through length five on 18 triples of sample labels, tests the single-record construction, and checks (7) on block sizes up to 4,096 pairs. For the fixed family, some numerical results are below. The entries are absolute differences in event probabilities computed by channel iteration. They are neither Monte Carlo estimates nor experimental observations. The fixed column uses the longer schedule $m\approx4\log(2)/\delta$.

| $\theta$ | Feedback cycles | One final probe | Majority | Fixed schedule |
|---:|---:|---:|---:|---:|
| 0.1 | 83 | 0.604182 | 0.676505 | 0.107568 |
| 0.01 | 837 | 0.835156 | 0.963964 | 0.108262 |
| 0.003 | 2,792 | 0.856641 | 0.989140 | 0.108253 |
| 0.0003 | 27,925 | 0.865082 | 0.998910 | 0.108253 |
| Limit | | $\sqrt3/2$ | 1 | $\sqrt3/16$ |

Lean covers the one-string upper bound (3) and the exact saturated result from the shared real compression. The sharpness examples, distribution bound, control strategies, and asymptotics are written derivations. [HARMONICS](HARMONICS.md) extends the four-level sign example to arbitrary depths, including a static recovery theorem.

