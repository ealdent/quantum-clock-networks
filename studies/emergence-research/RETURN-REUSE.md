# Certifying every future record of a finite clock

There is a general prediction theorem if the initial-ray test may also be asked **inside** a calibration run. The device one wants to certify has finite reachable dimension. The competitor can be arbitrarily large and arbitrarily fast. A quadratic number of measured probabilities, with one randomized delay statistic, bounds how far **any** future record distribution can deviate. This includes a reader who changes the next setting after each answer.

The key operation is an ordinary binary measurement of return to the preparation. Its **no** branch keeps the entire orthogonal component coherent. A reset to the preparation on every outcome would discard the information used below.

## 1. Prediction theorem

A run starts on the pure stationary state $g$, $U_tg=g$, $\|g\|=1$. We can measure $P_t=U_t P U_{-t}$, or $G=|g\rangle\langle g|$, with the Lüders update for both answers. The unitaries form a strongly continuous group. No other operations on the state are needed. In each device the return detector must measure its own prepared ray. Calibration settings and their order are chosen by the laboratory. Each run starts afresh and the device does not learn future randomized choices. The rival obeys these assumptions but has no known dimension, spectrum, energy floor or multiplicity bound.

Let $d$ be the reachable complex dimension of the **reference**, i.e. the dimension spanned by all finite projection words on $g$. This space is translation invariant. For $d>1$, put $p=\langle g,Pg\rangle\in(0,1)$. Define $r$ by the construction below. It is either $d-1$ or $2d-2$.

**Theorem.** From the reference alone choose at most
$$
                  36r^2+2r+1 \quad\text{binary probabilities},                       \tag{1}
$$
including one randomized statistic. Each run needs at most $4r+1$ questions before the final $G$, counting any interior use of $G$. The settings fit in an arbitrarily short interval of positive length. If all probability errors are at most $\varepsilon$, the total variation distance between the two laws of any future sequence of $N$ answers is bounded by
$$
   \boxed{\quad \min\{1,\,C(1+R)^2 L^2\varepsilon\},\qquad
       L=\sum_j\sqrt{m_j}.\quad}                                                    \tag{2}
$$
Here $R$ bounds the spread of the dates on each branch. A block of $m_j$ settings is fixed before the block starts and may depend on earlier blocks' answers. In particular $L=\sqrt N$ for a fixed schedule and $L=N$ for full feedback. One may include $G$ in the future sequence, or restrict it to ordinary clock questions. Rejected runs count in the probabilities. No bias conditional on a rare event is bounded by (2) without accounting for its probability.

The constant is finite for a specified reference, basis, window and delay distribution. It need not remain small across references or windows. The timing resource is the same one as in [RETURN-DELAY](RETURN-DELAY.md), for example a uniform delay on a short interval. A specified finite list of exact dates alone cannot give this uniform prediction guarantee over unbounded bandwidths. The $d=1$ case just uses $\Pr(P)$, as explained below.

At zero error the experiment identifies the full **real action** on the states used by the reader. This suffices for every probability. A separate question is how its real coordinates identify multiplication by $i$, addressed in section 6. The dependence on record length, date spread and calibration error is jointly sharp, already for one two-level reference. See [the forecast horizon](REUSE-HORIZON.md).

## 2. A real space that can be probed without phases

Use the inner product linear in the second variable. For any particular sequence of settings and specified outcomes let $w$ be the unnormalized final vector, $D_w=|w\rangle\langle w|$, $z_w=\langle g,w\rangle$ and
$$
        x_w=(I-G)D_wg=\overline{z_w}\,(I-G)w .
$$
These vectors lie in the **complex** perpendicular to $g$. Let $M$ be their real span, with inner product $(u,v)=\operatorname{Re}\langle u,v\rangle$. Words may include both answers to both types of question. Write $r=\dim_{\mathbb R} M$, $h_t=(I-G)P_t g$, and $A_t=(I-G)P_t|_{g^\perp}$. Then $x_{P_tg}=p h_t$. Also $U_s x_w=x_{w+s}$ by shifting the dates of the whole word, so $M$ is translation invariant.

Define the linear operations on self-adjoint matrices
$$
 \begin{aligned}
     T(D)&=D-GDG-(I-G)D(I-G),\\
     J_P(D)&=D+PDP-(I-P)D(I-P)=PD+DP.
 \end{aligned}                                                                     \tag{3}
$$
For $D=D_w$, $T(D)=|x_w\rangle\langle g|+|g\rangle\langle x_w|$. In particular
$$
             (I-G)J_{P_t}(T(D_w))g=A_t x_w+p x_w .                                   \tag{4}
$$
The left side is a real combination of $x$ vectors from words longer by at most two questions. This proves $A_t M\subseteq M$.

Here is a useful converse that also bounds the number of questions needed to build a basis. Start with the real span of the $h_t$ and close it under all $A_t$. Call the result $M_0$. It is translation invariant by covariance, and $M_0\subseteq M$. Put $K_0=\mathbb R g\oplus M_0$.

* If $\operatorname{Im}\langle g,P_t x\rangle=0$ for all $x\in M_0,t$, then $K_0$ is invariant under $P_t,G$. All branch vectors belong to $K_0$, with real $z_w$, hence $M=M_0$. The real span of branch vectors is exactly $K_0$ by the definition of $M$. Their pairwise complex inner products are real, since the adjoint of a word is its reversal. A real orthonormal basis of $K_0$ remains complex orthonormal and spans the reachable complex space, so $r=d-1$.
* Otherwise, for some $x\in M_0$ the vector $P_t x$ is $v+c\,ig$ with $v\in K_0$ and $0\ne c\in\mathbb R$. We already know $P_t K_0\subset K_0+\mathbb R ig$. Since $P_t^2=P_t$, subtracting $P_t v$ from $P_t x$ shows $P_t(ig)\in K_0+\mathbb R ig$. By translation invariance this holds at every date. Thus $K_0+\mathbb R ig$ is invariant for every operation. It contains $g,ig$, so contains the full reachable space as a real space. Hence $M=M_0=g^\perp$ there and $r=2d-2$.

In either case the only possible missing direction after taking $\mathbb R g\oplus M$ is $ig$. Call the two possibilities real and complex, referring to this dichotomy in the reached space. No choice of a real structure in the rival is assumed.

For the basis count start with all $h_t$ and repeat $M_{j+1}=M_j+\operatorname{span}_{\mathbb R}\{A_t x:x\in M_j\}$ until stable, starting this iteration anew with $M_1=\operatorname{span}_{\mathbb R}\{h_t\}$. Each strict increase costs one or more dimensions. By (4) the stage $j$ is contained in the span of $x_w$ with word length at most $2j-1$. A basis of $M$ therefore exists among lengths at most $2r-1$. All dates may be chosen very near zero. In the finite reference any real linear functional vanishing on the family of a word type in an open box vanishes on all dates by real analyticity. Select such a basis $x_i=x_{w_i}$, $1\le i\le r$, including $w_1=Pg$. This is possible since $p(1-p)>0$. The choices can be made in the reference.

## 3. The measured probabilities

Write $S_i=T(D_{w_i})$ and $a_i=|z_{w_i}|^2$. The Hilbert–Schmidt pairing of self-adjoint matrices is the real trace of their product. With $P=P_0$ we have
$$
 \begin{aligned}
        \tfrac12\operatorname{Tr} S_i S_j&=(x_i,x_j),\\
        \tfrac12\operatorname{Tr} S_i J_P(S_j)&=(x_i,P x_j)+p(x_i,x_j).               \tag{5}
 \end{aligned}
$$
For example $S_i$ has only off-diagonal blocks between $g$ and $g^\perp$, and (4) is precisely the lower off-diagonal block of $J_P(S_j)$. All occurrences of (3) are signed sums of three ordinary branches. To measure $\operatorname{Tr} D_{w_i}D_{w_j}=|\langle w_i,w_j\rangle|^2$, perform the word for $w_j$, the word for $w_i$ reversed with the same specified answers, then $G$ with yes. This gives the joint probability directly, since the projections are self-adjoint. The same applies to any extended words. No transposed state or simultaneous measurement of two branches is required.

1. Obtain (5) using at most $27r^2$ probabilities. The identity term of $J_P$ includes the Gram experiments. The longest case has two words, one extra $G$ branch on each side and one central $P$ branch, at most $4r+1$ interventions before the final test.
2. Also measure $a_i$ and $|z_{P w_i}|^2$ for all $i$, at most $2r$ more. In particular $a_1=p^2$. In either device the crucial identity is
$$
   \big(\operatorname{Im}\langle g,Px_i\rangle\big)^2
          =a_i|z_{Pw_i}|^2-\big(\operatorname{Re}\langle g,Px_i\rangle+p a_i\big)^2.    \tag{6}
$$
Indeed $\langle g,Px_i\rangle=\overline{z_{w_i}}z_{P w_i}-p a_i$. The real part is $(h_0,x_i)$ and $h_0=x_1/p$. These are measured by (5). This inference uses probabilities, even when $P$ has no known rank.
3. Choose a fixed small $h>0$ such that $\|T_s-I\|\le1/8$ for $0\le s\le h$, with $T_s=U_s|_M$. This is possible by continuity in finite dimension. Measure $(x_i,U_h x_j)$ by shifting the second word of the first line of (5). This costs at most $9r^2$ probabilities. The basis dates, $h$ and support of the delays can all be chosen in advance with enough room for these shifts. Stationarity allows us to translate each experiment as a whole.
4. The final statistic tests how the basis translates. Map $L:M\to(g')^\perp$ by $Lx_i=x_i'$ where primes denote the rival. Let $T_s=U_s|_M$ and take the score
$$
          J=\int\|U'_s L-L T_s\|_{\rm HS}^2\,d\mu(s).                                \tag{7}
$$
Here $\mu$ is a compactly supported probability satisfying the strong nonlattice condition. Choose its support sufficiently small to keep all the shifts of the basis experiments in the calibration window. The mean is zero for the reference. To implement it, expand the square on an orthonormal basis of $M$ expressed in the $x_i$. The terms are real Gram entries between ordinary $x_i'$ and translated $U'_s x_j'$, or between two entries with the same shift. Use the first line of (5) with the corresponding word shifted as a whole. There are finitely many types with bounded coefficients in $s$. The [one-bit encoding](MARKOV-ROBUST.md#one-output-bit) therefore gives (7) up to a known fixed scale and offset as one binary probability. This counts an independent draw of a delay and of one schedule type per trial.

Neither the imaginary signs nor the vectors in these formulas are measured directly. The assumption that an unsuccessful return implements $I-G$ coherently is used in (3), even though the last test of each experiment needs only its successful outcome.


## 4. Why an unseen dimension cannot spoil the estimate

Set $\eta=\sqrt\varepsilon$. Work at small error, increasing constants to cover the rest. In particular $p'=p+O(\varepsilon)$ since $p>0$. The Gram bounds give $L^*L=I+O(\varepsilon)$ in the real inner products. Normalize to a real isometry $W=L(L^*L)^{-1/2}$ on $M$. It differs from $L$ by $O(\varepsilon)$. Extend by $Wg=g'$ on $K=\mathbb Rg\oplus M$. Its image is orthogonal to $ig'$ in the real inner product. Constants can depend on the inverse Gram matrix of the chosen basis.

On $K$ the real compression of the rival's $P'$ agrees with that of $P$ to $O(\varepsilon)$ by (5), $h_0=x_1/p$ and the corresponding primed equality. Let $\Pi_K$ be the real orthogonal projection in the reference, $A=\Pi_K P|_K$ and write
$$
             P x=A x+\beta(x)ig,\quad x\in K,\quad
             \beta(x)=\operatorname{Im}\langle g,Px\rangle .
$$
In the real case $\beta=0$. In the complex case $\beta$ is not identically zero at zero date, by translation invariance and the dichotomy. In either case define $D$ as the projection onto $WK$ in the rival's **real** space, and $B=(I-D)P'W|_K$. Then
$$
       (Bv,Bw)=(v,(A-A^2)w)+O(\varepsilon)\|v\|\|w\|
                =\beta(v)\beta(w)+O(\varepsilon)\|v\|\|w\|.                         \tag{8}
$$
This follows from $(P')^2=P'$ and the compression estimate. In the real case it proves $\|B\|=O(\eta)$, so $P'W-WP=O(\eta)$ on the real reached space.

In the complex case choose a basis vector $x_i$ with $\beta(x_i)\ne0$. Equation (6) and $Wx_i=x_i'+O(\varepsilon)$ give
$$
                  |(ig',Bx_i)|^2=\beta(x_i)^2+O(\varepsilon).
$$
Choose the sign $\sigma$ of $ig'$ so $(\sigma ig',Bx_i)=\beta(x_i)+O(\varepsilon)$. By (8) the remainder orthogonal to $ig'$ has norm $O(\eta)$. More generally
$$
             Bv-\frac{\beta(v)}{\beta(x_i)}Bx_i=O(\eta)\|v\|
$$
by applying (8) to a vector annihilated by $\beta$. All components of $B$ off the selected axis are therefore $O(\eta)$. Taking the inner product in (8) against $Bx_i$ now yields
$$
       (\sigma ig',Bv)=\beta(v)+O(\varepsilon)\|v\|.
$$
The product of the two off-axis errors costs only $O(\varepsilon)$. Extend $W$ by $W(ig)=\sigma ig'$ in this case. The last diagonal entry of the compressed projection is $p'$ versus $p$. Symmetry gives the last row and column. Thus in both cases, on the real space used for the reference experiments,
$$
  \|W^*P'W-P\|=O(\varepsilon),\qquad
  \|P'W-WP\|=O(\eta).                                                               \tag{9}
$$
The second follows also by squaring the difference and using the projection equations. The return projections intertwine exactly. This is where testing a squared imaginary component matters. A norm estimate for a vector in an unknown perpendicular space alone would not pin the direction of that vector.

## 5. From one measured translation error to any future policy

On the real Hilbert space of maps out of $M$, the operators $Z\mapsto U'_s Z T_{-s}$ form a strongly continuous orthogonal group. Equations (7) and [the translation estimate](RETURN-DELAY.md#1-the-translation-estimate) give
$$
       \|U'_s W-WU_s\|\le C_0(1+|s|)\eta .
$$
Here we used $W-L=O(\varepsilon)$ on $M$ and exact invariance of the prepared axes. Conjugate (9) to get
$$
                       \|P'_s W-WP_s\|\le C_1(1+|s|)\eta .                          \tag{10}
$$
After translating a schedule by a common origin we can suppose $|s|\le R$. With feedback, center at the first ordinary question. Earlier return measurements on the initial state are deterministic and any private randomization can be conditioned on first.

If item 3 is omitted, (10) and the first estimate of [REPEAT, section 3](REPEAT.md#3-one-fixed-block) give $O((1+R)L\eta)$ in total variation by adding block errors in norm. Item 3 yields more. Since $Wx_i=x_i'+O(\varepsilon)$, it gives $W^*U'_hW=T_h+O(\varepsilon)$ on $M$. On the axes $g$ and, when included, $ig$, the translation and all cross terms are exact. The small-step bound is unchanged on adding these axes.

Apply [FORM-DRIFT, equations (1)–(5)](FORM-DRIFT.md) to these groups and (9). This gives
$$
              \|W^*P'_s W-P_s\|\le C_2(1+R)^2\varepsilon=:\kappa.                   \tag{11}
$$
The same holds for both answers and the return detector. For one fixed block of length $m$ [REPEAT, sections 3–4](REPEAT.md#3-one-fixed-block) bounds the stack of errors of the branch maps on this copy of the model by $O(\sqrt{m\kappa})$ in norm, and its compression by $O(m\kappa)$. That argument uses only (11), orthogonal projections and the finite real input dimension. The reverse bound controls a vector leaving this space and coming back. Thus for blocks chosen using earlier answers the amplitude error is $O(L\sqrt\kappa)$ and the compressed part is $O(L^2\kappa)$. The former enters probabilities only quadratically after the linear term is evaluated in the model space. This proves (2).

For $d=1$ there is a single reference state on which all answers are deterministic. Testing the first ordinary answer gives compression error at most $\varepsilon$ on that real line uniformly by stationarity, and the block result applies. In fact, follow the single predicted branch with its settings fixed. The same proof with one block gives $O(N\varepsilon)$ for the probability of ever departing from that branch, even for feedback.

## 6. What is identified

At zero error $W$ intertwines the full translations and both projections. In the complex case it sends $g,ig$ to $g',\sigma ig'$. Since each operator is complex linear, the same rule holds on every reached word and its multiple by $i$. Hence $W$ is either unitary or antiunitary onto the reached space. In the real case, inner products of the word vectors in the rival are again real. Reverse one word and use that every $Wv$ for $v\in K$ has real inner product with $g'$. Thus $W$ extends by complex linearity to a unitary on the reached spaces.

There is also a nearby complex-linear or conjugate-linear isometric embedding at positive error with the **norm** estimates of section 5. To see this in the complex case, choose finitely many fixed words whose state vectors form a complex basis. Telescoping (10) on these words and their $i$ multiples gives $W(iv)=\sigma iWv+O(\eta)\|v\|$ on the whole space. Replace $W$ by $(Wv-\sigma i W(iv))/2$. In the real case take a real orthonormal basis of $K$ made of real combinations of finitely many word vectors and extend $W$ complex linearly. Imaginary parts of their new inner products are $O(\eta)$ by telescoping on the corresponding reversed products and using the real inner product with $g'$ as above. In both cases the resulting map has complex Gram error $O(\eta)$ and still maps $g$ to $g'$. Project the other images of an orthonormal basis beginning with $g$ into its complex perpendicular and apply polar normalization there. This costs $O(\eta)$ in norm, so preserves the estimates of order $(1+|s|)\eta$. No closeness of unbounded generators in operator norm follows.

The resulting interpretation is precise. A finite stationary model makes a testable claim about everything that a reader can see under these interventions, despite unrestricted invisible levels. Neither the acquisition of a trusted return detector nor an autonomous origin for the controlled order of the tests follows from the model.

## 7. Closest existing methods

There are algorithms for [equivalence of sequential circuits](https://arxiv.org/abs/1811.07722) and [quantum finite-state machines](https://arxiv.org/abs/1901.02173), work on [open-system identifiability](https://arxiv.org/abs/1401.5240) and on [learning hidden quantum Markov models](https://arxiv.org/abs/1710.09016). [Universal robust prepare-and-measure self-testing](https://arxiv.org/abs/2003.01032) studies a different access model with a dimension upper bound. [Robust temporal measurement certification](https://arxiv.org/abs/2110.01041) is an important predecessor concerning unknown dimensions and a specific preparation. Signed sums of Lüders maps, real Gram reconstruction, the operator powers in (8), and polar normalization are established techniques.

The result proposed here uses the extra **reusable ray measurement** to get a small real span from one pure preparation, its missing direction from a squared component, and a precision-dependent guarantee for all later records of a translated family. The comparison with [the final-test-only experiment](RETURN-STABLE.md) is operationally significant. The latter uses fewer kinds of intervention. The present proof does not justify treating the two data sets as interchangeable.

