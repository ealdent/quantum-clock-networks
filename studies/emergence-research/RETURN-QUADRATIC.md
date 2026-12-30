# How many return probabilities certify a proposed clock?

A clock with many energy levels can have few directions accessible to its first few questions. This changes the cost of testing it. Instead of identifying a space of density matrices, track the new *state vectors* that each additional question can reach.

Use the two records in [RETURN-TEST](RETURN-TEST.md#1-what-to-record). Every intervention before the last is the binary projection $P_t=U_t P U_{-t}$ or its complement, the input is a unit vector $g$ with $U_tg=g$, and the last intervention tests the input ray. Dates are calibrated, arbitrary and ordered. The rival obeys the same model, with strongly continuous translations. Its dimension, spectrum and prepared energy degeneracy are unrestricted.

## 1. Result

**Finite certificate.** Given a reference with reachable complex dimension $d$ and a requested depth $m\ge1$, one can specify in advance at most
$$
                          \lfloor 9d^2/4\rfloor+2                                      \tag{1}
$$
joint probabilities, each of depth at most $m$ before the return test. Exact agreement forces all complex ordered amplitudes through $m$ to agree at all dates up to one simultaneous conjugation. Depth $d$ therefore suffices for the whole reachable model by [the product theorem](BOUNDARY.md#6-a-sharp-length-for-determining-an-entire-orbit). The experiment checks a *given* reference. It can use that reference to choose its dates. The same finite list need not work for every possible reference.

**How close is the count?** For depth one a single probability suffices. For depth two the worst cost grows linearly in $d$. For every fixed $m\ge3$ the worst cost grows quadratically. Here “worst” ranges over references of reachable dimension at most $d$, the experiment can depend on the reference, and the comparison asks for *all amplitudes through that depth*. More precisely the [lower bounds](RETURN-LOWER.md) require at least

| Depth | Number of joint probabilities for some reference |
|---|---|
| $2$ | $\lceil(d-2)/2\rceil$ for $d\ge 3$ |
| $2k+1\ge3$ | $\lceil L^2/2\rceil$ where $L=\lfloor(d-m+1)/2\rfloor\ge1$ |
| $2k\ge4$ | $\lceil L^2/2\rceil$ where $L=\lfloor(d-m+2)/3\rfloor\ge1$ |

The constant in (1) is an upper bound. The lower bounds do **not** settle the minimum cost when longer words up to $m=d$ are allowed. A bound on the number of distinct probabilities is also very different from a bound on the number of experimental runs. With unbounded rival frequencies no finite list ensures uniform prediction even for tiny positive measurement errors. See [the recurrence example](RETURN-FINITE.md#4-what-fails-at-finite-precision).

The [density matrix construction](RETURN-FINITE.md) remains an independent proof of finiteness. It gives a deterministic grid for much of the design and polynomial arithmetic cost, but can require order $d^4$ probabilities. The following better count uses generic dates and one finite sign disambiguation. It is an existence and exact identification result.

## 2. What is known before each new depth?

Write $w_x=P_{x_n}\cdots P_{x_1}g$, $z(x)=\langle g,w_x\rangle$, with the empty word giving $g,1$. For a fixed word let $u,v$ be its amplitudes after deleting the first and last labels, respectively. From the preceding depth take $u,v$ as known, with a common orientation chosen for the rival when necessary. The two records are $A=|z|^2$ and $B=|z-u|^2$. Reading $B$ on the reversed word gives $|z-v|^2$.

* If every shorter amplitude is real, $A,B$ give $\operatorname{Re}z$ and $|\operatorname{Im} z|$ wherever $u\ne0$.
* If some shorter amplitude is nonreal, $A,B$ and the reversed $B$ give $z$ wherever $\operatorname{Im}(\bar u v)\ne0$. These are two independent real linear equations after subtraction.

Call a word satisfying the relevant condition usable. Along the reference, usable words are open and dense, of full Lebesgue measure. For the first claim use the all-equal date tuple where $u=p=\|Pg\|^2$. The first probability $p^2$ handles $p=0,1$ completely. For the second claim take the first nonreal order, choose a nonreal tuple with nonzero last deletion, and repeat its first label to reach the desired depth. Its first deletion keeps the nonreal amplitude and its last deletion gives a nonzero real amplitude. Finite-dimensional reference amplitudes are real analytic, so one witness suffices. These facts also follow from the [continuum proof](RETURN-TEST.md#2-proof-at-every-depth). No density or analyticity condition is imposed on the rival's spectrum.

Let $V_j$ be the complex span of words through length $j$, $V_{-1}=0$, $D_j=V_j\ominus V_{j-1}$, and $a_j=\dim D_j$, in the reference. In particular $a_0=1$ and $\sum a_j=d$. Every $V_j$ is invariant under translations. At level $k\ge1$ put
$$
     C=(I-E)P|_{V_{k-1}},\qquad E=\Pi_{V_{k-1}},\qquad b_k=\operatorname{rank}C.
$$
Then $C$ vanishes on $V_{k-2}$, and the translates of its range span $D_k$. Thus $b_k\le\min(a_{k-1},a_k)$. A level of size zero ends the growth.

Through order $2k-1$, the complex Gram matrices identify $V_{k-1}$ in the two systems, using word vectors as generators. This identification intertwines the translations, because they shift all labels. The compression $F=EP|_{V_{k-1}}$ agrees by the odd words with middle date zero. Hence
$$
                                C^*C=F-F^2                                            \tag{2}
$$
is known, including the norms and mutual inner products of all exit vectors $Cw_x$. It says nothing yet about their relative orientations at *different* dates. Those are precisely the measurements needed at the next even depth.

## 3. Even depth $2k$ identifies translations on a new space

If some lower word is nonreal, work over $\mathbb C$ using the already fixed orientation. If all lower words are real, work over $\mathbb R$ in both systems, with real scalar product $\operatorname{Re}\langle\cdot,\cdot\rangle$. In the real case take the real span of the previous word states. Its complexification is $V_{k-1}$ since all their complex Gram entries are real. The compression has real coefficients there, so projecting a length-$k$ word onto this previous space gives exactly its complex projection. The residual is complex-orthogonal to the previous space. Equation (2) is real in these coordinates and the initial exit space has real dimension $b=b_k$.

Let $r$ denote the dimension over the chosen field of the span of the translates of those exits. In the complex case $r=a_k$. In the real case $r\le 2a_k$, with $r=a_k$ if every amplitude through $2k$ is real. For $b=0$ equation (2) forces zero exits even for the rival, which finishes this level. Otherwise proceed as follows.

### Choose two bases and two shifts

Take two independent choices of basis of the same initial exit space,
$$
                  X_i=Cw_{x_i},\qquad Y_j=Cw_{y_j},\qquad 1\le i,j\le b,
$$
with prefixes of length exactly $k-1$. Such prefixes suffice since $C$ kills shorter words. For $k=1$ both use the empty list. The change of basis is known in both systems by (2).

Choose a sufficiently small $h>0$ and $\tau=\sqrt2\,h$. The powers $U_h^j$ for $j\ge0$ applied to the exits span the new reference space. For example choose $h$ separating the finitely many frequencies of the reference, including their negatives and zero in the real case. Polynomial interpolation gives each spectral component from powers. In the real case conjugate pairs in the interpolation give real coefficients for real translations. Equivalently one can approximate a finite spanning set of nonnegative dates by multiples of $h$. Nonnegative dates span the whole space since a finite-dimensional translation-invariant span for positive shifts also admits their inverses.

There are positive integers $\ell_j$ with $\sum_j\ell_j=r$ such that
$$
                 U_h^qY_j,\qquad 0\le q<\ell_j                                      \tag{3}
$$
form a basis. Scan by increasing $q$, breaking ties in fixed column order, and keep independent vectors. Once a column is skipped, its shifted dependence involves only earlier columns at the next step. It will never be needed again.

### Only $2br$ scalar products

For each $i,j$ test the following products in the chosen field.
$$
 \begin{array}{ll}
     (X_i,U_{qh}Y_j),&1\le q\le\ell_j,\\
     (X_i,U_{qh-\tau}Y_j),&0\le q<\ell_j .
 \end{array}                                                                         \tag{4}
$$
Each is read from one usable word, using two or three probabilities. Append zero to each of $x_i,y_j$ to make halves. Translate the entire $y_j$ half by the desired lag, then concatenate the reversed $x_i$ half. The amplitude is the full inner product. Subtract the known inner product of the two components in $V_{k-1}$ and use the relevant field. In the real case the subtracted term is real.

All the required words can be made usable simultaneously. Impose the conditions in advance for $1\le q\le 2d$ and $0\le q<2d$, respectively. For each test the two prefixes and $h$ parametrize every tuple modulo a common translation if $h$ is allowed to vary over the line. Indeed the difference between the two central dates is a nonzero multiple of $h$. This is why two independently chosen bases are convenient. A nontrivial analytic test on tuples stays nontrivial in these variables. Intersect the finitely many open dense conditions with the basis conditions and the open interval of admissible $h$. For $k=1$ the only shorter amplitude needed is $p$. This argument does not assert that every predetermined $h$ works.

### Why a rival cannot hide additional components

The first row of (4) and (2) give the Gram matrix of (3). To compare powers $p,q$ with $q\ge p$, shift both back by $p$ steps and express the unshifted left $Y_i$ in the $X$ basis. Negative differences follow by adjunction. The same data give the inner products between (3) and **each next vector** $U_h^{\ell_j}Y_j$. If the difference is negative, its magnitude is less than the length of the other column. The norm of the next vector is already known. Its reference expansion in (3) therefore has zero squared error in the rival. The isometry defined by matching (3) intertwines the step $h$ on the whole span, including the last vector of every column.

The second row of (4) gives the inner products of $U_\tau X_i$ with (3). Again their norms are known, so the same isometry carries each $U_\tau X_i$ to its partner without any unmeasured part. Translations commute, and the $X_i$ generate (3) under powers and linear combinations. This proves intertwining for $\tau$ on the whole space. The two shifts act onto the finite copy, so their inverses also intertwine. Integer combinations of $h$ and $\tau$ are dense. Strong continuity extends the identification to every translation.

Every length-$k$ residual is a translate of an initial exit because the last label can be set to zero by shifting the entire prefix. This proves agreement for all $2k$-amplitudes in the complex case and their real parts in the real case.

### Recover the imaginary part in the real case

We have also measured $A$ at the entries of (4). For every such full word the known real part leaves only two possible imaginary parts. The lower component is real. For lag zero the imaginary part of an exit inner product is zero by (2). The same differences of powers used for the Gram matrix now show that the imaginary part of the complex inner product on the real basis (3) has only finitely many possible matrices. This step uses **real** coefficients in changing from the $X$ to the $Y$ basis. There is no free complex rephasing of those columns.

Each candidate matrix gives a real analytic function $I$ of all the dates at this order. Indeed the residual coordinates for every half are the reference coordinates, and the missing term is a real alternating form on those coordinates. Discarding impossible matrices is optional. If the reference is real at this order, every measured imaginary part vanishes, hence the entire form is zero. Otherwise one extra all-yes probability at a generic tuple fixes the whole imaginary function up to its overall sign. To see this, for every candidate with $I^2$ different as a function from the reference square, avoid the zero set of that difference. There are only finitely many such sets. Any remaining candidate satisfies $(I-I_{\rm ref})(I+I_{\rm ref})=0$ everywhere. Analyticity on a connected space forces a single sign. Fix that orientation for all higher orders.


## 4. Odd depth $2k+1$ identifies one compression

The whole $V_k$ is now identified by the complex Gram matrix. The space $S=V_{k-1}+PV_{k-1}$ is known in it, including the action of $P$ on $S$. Indeed $P$ sends a known earlier word to the word with zero appended, and $P^2=P$ fixes that output. Thus $S$ is invariant, and by self-adjointness there are no cross terms with its orthogonal complement. Put $J=V_k\ominus S$. Only a Hermitian compression to $J$ remains to be identified, with
$$
                            c=\dim J=a_k-b_k .
$$
This compression need not itself be a projection.

Choose $c$ length-$k$ words whose projections to $J$ form a basis. If all lower words are real, use real coordinates, possible by the real Gram matrix and by the real description of $S$. For every pair, take one word followed by zero and then the reverse of the other. These test the Hermitian matrix entries after subtracting the known contribution from $S$. For the $c$ diagonal entries the full amplitude is $\|P w_x\|^2\ge0$ so $A$ alone suffices. For the off-diagonal pairs the two prefix choices are independent variables. Usability is generic also at fixed central date zero by translation invariance. With a previously fixed complex orientation, three probabilities per pair suffice. With all lower words real, two give real parts and the magnitudes of imaginary parts, since the known contribution from $S$ is real. This gives finitely many possible imaginary matrices just as at an even depth. One extra $A$ at a generic tuple suffices at the first nonreal order. If the reference stays real no extra is needed.

Stationarity recovers every central date, so this completes the step. The extra sign choice in sections 3 and 4 costs **at most one** probability in the entire induction. The sign at the first nonreal order sets the convention for every later complex measurement.

## 5. Counting the probabilities

Use $p^2$ once. Level $k$ includes its even step and, if requested, its odd step. Write $a=a_k$, $b=b_k$, $c=a-b$, $y=a_{k-1}$. Omitting the single possible extra sign measurement, the upper bounds are

| Case | Even | Odd | Bound for both |
|---|---:|---:|---:|
| Real through both orders | $4ab$ | $c^2$ | $a^2+3ay$ |
| Real through the even order, first nonreal at the odd order | $4ab$ | $c^2$ | $a^2+3ay$ |
| Already nonreal before the even step | $6ab$ | $c+3\binom c2$ | $1.5a^2+4.5ay$ |
| First nonreal at this even step | $8ab$ | $c+3\binom c2$ | $8ab+1.5(a-b)^2$ |

Missing odd steps only decrease these bounds. The inequalities use $b^2\le ab$ and $b\le y$. For depth two alone, $b_1\le1$ gives at most $8(d-1)+2$ probabilities including the first test and possible sign measurement.

For (1), charge each nonexceptional level at most $\tfrac94 a^2+\tfrac92 ay$. There is at most one exceptional last-row level. At its predecessor the real-case bound applies, so its own square term costs only $y^2$. If the exception is at level one, use $y=a_0=1$ and the same spare budget. Then
$$
                  y^2+8ab+\tfrac32(a-b)^2\le\tfrac94(a+y)^2.
$$
The left side increases with $b$ up to $\min(a,y)$. At $b=y\le a$ the slack is $(a-y)(3a+y)/4$. At $b=a\le y$ it is $(y-a)(23a+5y)/4$. Thus the exceptional pair is covered by the two square terms and their cross term. The preceding cross term is still available for the previous pair. Summing uses at most $\tfrac94(\sum_j a_j)^2$. Add one preparation test and at most one sign test. All settings can be fixed from the reference before collecting data.

## 6. Relation to existing methods

A truncated collection of matrix moments can determine a shift by the absence of any residual norm. [Zagorodnyuk's matrix moment paper](https://arxiv.org/abs/1012.1534) and [operator moment paper](https://arxiv.org/abs/1501.02396) treat general parametrization and determinacy questions. [Beinert and Hasannasab](https://arxiv.org/abs/2103.10086) connect dynamical sampling with phase retrieval and system identification. [Leshem and collaborators](https://arxiv.org/abs/1604.06933) study a discrete sign problem with Fourier support. General identifiability obstructions appear in [Burgarth and Yuasa](https://arxiv.org/abs/1104.0583) and [Schirmer and Langbein](https://arxiv.org/abs/0911.5429). The scenario also differs from [sequential dimension witnesses](https://arxiv.org/abs/2102.04608) and [certification of selected measurements](https://arxiv.org/abs/2110.01041).

The candidate contribution is the combined experiment and scaling under this specific resource restriction. Two classical answer strings and one trusted input-ray test determine the new translation space at each level, including the first order for which the real data admit a complex orientation. The measurement counts are for scalar joint probabilities. They give neither a noise threshold nor an efficient method for deciding which nearly dependent vectors to keep. The classification of prior work here is provisional.


## 7. Verification boundary

The [continuum theorem](ModularTime/BackStationary.lean) is an end-to-end Lean proof for a finite reference. For the sharper finite count the following parts are separately mechanized.

* [`small_basis`](ModularTime/StepSmall.lean) gives the column basis (3) at every sufficiently small positive step. [`lengths`](ModularTime/StepLengths.lean) proves existence by maximizing the size of a linearly independent family of initial column segments.
* [`compressed` and `cost`](ModularTime/StepCompressed.lean) prove that the two lists of $br$ products in (4) and the known zero-lag data force an isometry intertwining every real shift, over either field. These proofs use [norm saturation](ModularTime/StepGram.lean), [the second set of tests](ModularTime/StepSecond.lean) and [the irrational-ratio lemma](ModularTime/StepFlow.lean).
* [`one_more`](ModularTime/StepDisambiguate.lean) proves the common sign result for a finite list of candidates analytic along connecting paths. [`Ledger.quadratic`](ModularTime/StepBudget.lean) proves the arithmetic bound from the stated per-level costs.
* [The numerical tests](verification/quadratic.py) reconstruct the two shift matrices from mixed products, including unequal column lengths $(2,2,1)$. In a first-nonreal-at-four example the extra $A$ left just two conjugate forms among 4,096 entry sign patterns. The odd test also covers real and nonreal preceding orders.

The generic selection of usable word tuples, passage from physical words to the abstract level data, and assembly of these pieces into (1) are proofs in this note. There is no claim of a single end-to-end Lean theorem for the quadratic count.

