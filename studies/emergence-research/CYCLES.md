# How much of a clock survives in one bit? A sharp fourth-order test

In the [parity experiment](ERASED.md) each batch keeps only the parity of its negative answers. The laboratory knows the batch length and the distribution from which each setting was independently drawn. There are no saved dates, selected labels or orders. Equivalently, supply ordinary scalar moments of individual weighted sums of fixed questions. Each probability here is an ideal ensemble frequency.

**Candidate result.** For a visible finite ground clock, resolving the remaining ambiguity at third order is a problem of circulations on a graph of energies. A fourth measurement deletes edges whose endpoints have different diagonal entries of the question. A forest in the resulting graph certifies reconstruction. This works against arbitrary ground-clock models, even when the competing Hamiltonian has a continuous spectrum and there is no upper bound on its dimension. There are two six-level clocks satisfying the fourth-order test that agree at every lower order and have different internal histories. No smaller visible clock can have that property under these hypotheses.

This complements the [algebraic result with no clock assumption on the rival](ERASED.md#2-no-clock-assumption-on-the-competing-device). Here the physical restriction on rivals buys a different test on the reference, including regular ladders with repeated gaps.

## 1. What is determined

In the reference let $H$ have $d\ge2$ simple energies $\{0\}\cup E$ with all $E$ strictly positive. Prepare the ground $g$ and use $P_t=e^{-itH}P e^{itH}$. Assume $Pg$ has a component at every level. Write
$$
 m_a=\|\Pi_a Pg\|^2,\qquad e_a=\Pi_a Pg/\sqrt{m_a},\qquad
 C_{uv}=\langle e_u,P e_v\rangle,\qquad d_u=C_{uu}.
$$
Here $\Pi_a$ is the spectral projection. The letter $d$ alone denotes dimension. Make a graph on the **positive** energies, joining distinct $a,b$ if $u=a+b$ also belongs to $E$. At degree four keep only those edges with $d_a=d_b$.

* A forest at degree three suffices with batches of length at most three. This holds for every $d\le5$ and all spectra without additive resonances. An equal split $u=2a$ causes no edge.
* A forest after the deletion at degree four suffices with batches of length at most four. For instance this holds for distinct excited diagonal entries, even on a consecutive integer ladder. For any fixed nontrivial projection rank and simple energy list, the diagonal inequalities and visibility hold almost surely for a Haar-random orientation of the projection. Each failure is a proper real analytic equality, as can be seen by choosing coordinate projections or including a superposition of two coordinate vectors.

The data can be taken at **$n\ge4d-2$ generic distinct undated settings**. A competing account assigns one real date to each supplied label. It has a nonnegative Hamiltonian, a pure ground preparation and translates of one orthogonal projection, with no other dimension or spectrum hypothesis. Degeneracy of its ground is allowed. The result determines the visible energies and dates up to a choice of unit, origin, direction and, for commensurate spectra, integer laps of the fundamental cycle at individual labels. It determines the whole realization on the reachable subspace, up to unitary equivalence or conjugation for reversed direction. In particular it fixes all ordered records for all dates and the relative survival signal. If the full continuous label set is supplied, take a generic finite subset and then compare each additional label to that subset.

The test is sufficient. A remaining cycle is a possible **linear** ambiguity. Positivity and projection identities can forbid it. No universal obstruction at fourth degree is claimed.

## 2. Calibrating time from the first two moments

The first moment gives $p=\langle g,Pg\rangle$ and $m_0=p^2$. The polarized second moments give
$$
   \operatorname{Re}\langle P_sg,P_tg\rangle
          =m_0+\sum_{a\in E}m_a\cos(a(s-t)).
$$
The finite positive comparison theorem in [RECOVERY](RECOVERY.md) applies with $D=2d-1$ frequencies including zero and both signs. The proof there covers arbitrary competing positive measures when two true frequencies have irrational ratio. In this case the dates and frequencies lift to the real line.

**Commensurate case.** Write $E=\omega\{k_1,\ldots,k_{d-1}\}$ with $k_j$ positive integers of gcd one. Put $x_i=\omega(T_i-T_o)/(2\pi)$ using one reference label $o$. The constant-modulus step in [RECOVERY](RECOVERY.md#why-only-the-original-phases-have-constant-modulus) still applies. Every competitor frequency $f$ in the symmetrized spectral support has a row
$$
        f(S_i-S_o)/(2\pi)=k x_i+m_{ki},\qquad m_{ki}\in\mathbb Z,
$$
with $k$ one of the signed integers or zero. Every true row occurs. The integer offsets can initially depend on the particular competitor frequency too. For two rows $k,l$ and columns $i,j$ different from $o$ and each other, the determinant is zero. The quadratic terms cancel. Independence of $1,x_i,x_j$ over the rationals forces $k m_{li}=l m_{ki}$ and likewise at $j$. This independence holds generically for all the pairs. A row with $k=0$ is entirely zero. The other rows thus have the form $k(x_i+r_i)$ with common offsets. Bézout gives $r_i\in\mathbb Z$. Since the table also factors via the competing dates, its nonzero frequencies are proportional to $k$ with one common nonzero multiplier. The individual $r_i$ are exactly undetectable laps.

In either case positivity and independence of the sampled frequency columns determine their weights, by testing with dual rows on both sides of the Gram matrix. Reflect the competing dates and conjugate the competing Hilbert space if necessary, rescale and move both origins. Then all actual exponentials on the visible energies agree on the sample. The mass $m_0=p^2$ and $\langle g,Pg\rangle=p$ force $\Pi_0 Pg=pg$ also in the rival, by equality in Cauchy–Schwarz. Thus $e_0=g$ in each. From now on every matrix in the competitor is **compressed** to the span $V$ of its $e_a$, until we prove this space invariant. In particular
$$
 C_{a0}=\sqrt{m_a},\qquad C\sqrt m=\sqrt m,\qquad
        (P_{T_j}|_{\rm comp})_{uv}=e^{-i(u-v)T_j}C_{uv}.           \tag{1}
$$
An extra label is calibrated by the coefficients of its Gram row in the independent sample columns. Incommensurate energies distinguish dates and commensurate ones distinguish phases. The invisible part of a rival need not be periodic at this stage.

## 3. A finite way to isolate the resonances

Write $F=\{0\}\cup E\cup(-E)$. For arbitrary real coefficients let $Z=\sum_j z_jP_{T_j}$. If $\sum_j z_j e^{-ifT_j}=0$ for $f\in F$, then $Zg=0$ in both models. From $m_3(U+Z)-m_3(U)$ we know $(Ug,ZUg)$, with the real inner product. Vary $U$ through the real combinations, allowing the identity too. Their input vectors span the whole excited part of $V$ over the reals, as follows from independence of the sampled exponentials and conjugate symmetry. Real polarization therefore determines the compression of $Z$ on those levels, including imaginary entries by using $i e_a$. Its ground column vanishes.

For any gap $f=u-v\notin F$, some such real $z$ has nonzero response at $f$. The $D+1$ exponentials on $F\cup\{f\}$ are independent on generic dates, by an analytic minor and independence as functions on the line. The nullspace on $F$ is closed under conjugation, so one of the real and imaginary parts of a separating vector works. There are only finitely many gaps to check. By (1), **all entries at gaps outside $F$ are already determined**. This step avoids a quadratic number of settings to resolve all excited gaps separately.

Choose interpolating coefficients $l^f$ with
$$
     \sum_j l^f_j e^{-ikT_j}=\mathbf 1_{k=f}\qquad(k\in F)
$$
and $l^{-f}=\overline{l^f}$. Set $X_f=\sum_j l^f_j P_{T_j}$ so $X_{-f}=X_f^*$. These operators are only arguments of the complex multilinear extension of the measured symmetric tensors. In both models,
$$
   X_a g=\sqrt{m_a}e_a,\quad X_{-a}g=0\ (a>0),\qquad X_0g=pg.
$$
Put $B=X_0-pI$. It is self-adjoint and kills the source. For a list write $[A_1,\ldots,A_k]$ for the **sum** of the $k!$ expectations of the products in all orders. Repeated arguments are counted with their multiplicities. Thus
$$
       [X_{-a},B,X_a]=m_a(d_a-p).
$$
Only one order survives, so every $d_a$ is known. The whole compression of $B$ is now known, since gaps outside $F$ were handled first.

## 4. Where cycles enter

Use $W_{uv}=\sqrt{m_u m_v}C_{uv}$. For $a,b>0$ with $u=a+b$ all in $E$, just two orders can contribute to
$$
           [X_{-u},X_a,X_b]=W_{ua}+W_{ub}.                         \tag{2}
$$
When $a=b$ this fixes the one entry. For distinct summands it leaves a split. In the difference between two accounts write the edge flow from $a$ to $b$ as $\Delta W_{a+b,a}$, with its negative in reverse by (2). These are the only possible unknowns in the lower triangle.

The sum of differences strictly to the left of each diagonal entry vanishes by pairing the splits with equal total. The full row sum is $m_u$ by (1), and the diagonal is known. Hence each sum to the right vanishes too. Conjugate to obtain
$$
                \sum_{u>a}\Delta W_{ua}=0 .
$$
This is precisely zero divergence of the edge flow at $a$. Conversely a circulation gives a Hermitian variation with these linear constraints and all third moments unchanged. To see the last statement expand each ordinary triple. A varying entry with $u>a$ carries the three frequencies of $u$, $a$ and $u-a$ with the last two of the same sign. Its paired term with $a$ and $u-a$ exchanged cancels upon symmetrization, as does its conjugate. This proves the linear characterization at degree three.

A forest admits no such nonzero flow. Remove leaves until no edges remain. At most four positive levels cannot support a cycle. In a cycle its greatest vertex has two distinct neighbors, so the two sums with them give two further vertices above it. Including at least three vertices on the cycle requires at least five positive energies.

### What the fourth moment resolves

Before using any products of compressions, rule out leakage of $B$ from $V$ in the rival. The data give
$$
             [X_{-a},B,B,X_a]=2m_a\|B e_a\|^2 .
$$
The true value equals the norm calculation with the known compression, because the reference is exhausted by its visible lines. Equality forces $B e_a\in V$ in the competitor by Pythagoras. The ground case holds too.

For $u=a+b$ as above, compare $[X_{-u},X_a,X_b,B]$ in the two accounts. Only the four terms with $B$ in an interior position, negative frequency on the left and positive on the right, can contribute. With right endpoint $X_a$ the middle is $BX_b+X_bB$. The matrix difference of $X_b$ on $V$ is supported at gap $b$ by interpolation and the already determined outside gaps. In the $(u,a)$ element of the difference only $B_{uu}$ or $B_{aa}$ can therefore enter. This calculation is valid even if $X_b$ has leakage. It gives
$$
 0=(d_u+d_a-2p)\Delta W_{ua}+(d_u+d_b-2p)\Delta W_{ub}
              =(d_a-d_b)\Delta W_{ua}.                          \tag{3}
$$
Consequently every unequal-diagonal edge is deleted. The remaining divergence condition proves uniqueness if the surviving graph is a forest.

**Closing the reconstruction.** The now known matrix $C$ is a projection in the reference. In the competitor let $J:V\hookrightarrow\mathcal H'$ be inclusion. Then
$$
 ((I-JJ^*)P'J)^*((I-JJ^*)P'J)=C-C^2=0.
$$
Thus no hidden directions couple to $V$. The same holds for every translate since $V$ is spanned by eigenvectors, contains the source and reduces the translation group. Conversely the sampled first vectors span $V$ over the complex numbers. This identifies exactly the reachable realization and the generator there, including arbitrary future dates. It does not identify unused spectators or the energy offset.

## 5. Six levels where four tests are necessary

Take $H=\operatorname{diag}(0,1,2,3,4,5)$ and $g=e_0$. In six dimensions write $Q$ for the all-ones matrix divided by six. The following auxiliary matrices are on the five excited levels, indexed $1,\dots,5$. Let $J$ exchange $1,2$ and $4,5$, fixing $3$. Define
$$
 D=\begin{pmatrix}
 0&0&1&-1&0\\
 0&0&-1&0&1\\
 1&-1&0&1&-1\\
 -1&0&1&0&0\\
 0&1&-1&0&0
 \end{pmatrix},\quad
 A=I-\mathbf1\mathbf1^*/5,\quad B=(D^2-A)/4,\quad F=A-B .
$$
Here $\mathbf1$ is a column of ones. Set
$$
 R_\pm=\frac A2+\frac{2JB\pm D}{6}+\frac{\sqrt2}{3}JF,\qquad
 P_\pm=Q+(0\oplus R_\pm).
$$
For a short check, $JD=-DJ$, $D\mathbf1=0$, $B,F$ are orthogonal projections with $D^2=5B+F$. They commute with $J$. The square of $R_\pm-A/2$ is $A/4$. Since $R_\pm$ vanish on $\mathbf1$ and have trace two, $P_\pm$ are rank-three projections. The shared ground column is constant $1/6$, and all visible masses are $1/36$ including the ground. Both diagonals are
$$
                 (1/6,1/2,1/2,5/6,1/2,1/2).
$$

The difference $D/3$ on the excited levels is a circulation around $1,2,3$ with sums $3,5,4$. The extra edge $1,4$ is a leaf. Equations (1)–(2) and section 4 prove agreement through degree three on the entire line. At degree four the two edges meeting $3$ are deleted, leaving a forest. For instance $u=4,a=1,b=3$ gives a nonzero difference in the fourth-order sum with $B$ from section 3 equal to $-1/324$ when subtracting the value for $P_-$ from that for $P_+$. No reversal or choice of units can turn these models into the same clock. Their energy lists already fix the unit and their matrices are real in the fixed ground-column convention.

**Physical difference.** Let $u$ now denote the unit constant vector in six dimensions and write $h_\pm=P_\pm H P_\pm$ on their ranges. The first two moments at $u$ agree and the mean is $5/2$. For powers three and four the plus-minus differences are $-2/27$ and $-22/27$. All these identities can be checked by ordinary matrix multiplication over $\mathbb Q(\sqrt2)$. Thus the difference of fourth central moments is $-2/27$. For the survival signals $D_\pm(t)=1-|\langle u,e^{-ith_\pm}u\rangle|^2$ this gives
$$
                D_+(t)-D_-(t)=\frac{t^4}{162}+O(t^6).
$$
To see the coefficient, the fourth power in the squared survival amplitude is $(\mu_4+3\mu_2^2)/12$ in centered moments. The clocks predict different conditional histories even though their initial speeds and every three-step parity record are identical.

### Independent checks

[erased.py](verification/erased.py) verifies the matrices, cancellations and Taylor coefficients with exact rational arithmetic in the quadratic extension. A separate floating-point calculation uses the outcome maps to generate biases, polarizes them by subset sums and reconstructs the matrix. The calibration in this implementation is an **already known** grid of eleven roots of unity, sufficient for interpolating these eleven signed frequencies. This implements sections 3–4 and tests the observable difference. It is separate from the generic undated theorem, which here asks for 22 settings. There were 1,364 count lists per model. The first three symmetric tensors agreed within $6\times10^{-16}$, and the largest fourth tensor difference was $0.01898$. The real example gives linear systems of ranks nine and ten, respectively, for ten strictly lower excited entries. The two reconstructed matrices had Frobenius errors below $2.1\times10^{-14}$.

## 6. What is established and what to test next

The parity identity, Weyl symmetrization and projection compression have clear antecedents in [the earlier literature](ERASED.md#5-earlier-work-and-scope-of-the-claim). [Schwonnek and Werner](https://arxiv.org/abs/1802.08342) in particular consider distributions of arbitrary linear combinations. Fourier support also plays a central role in [thermal multi-point spectra](https://arxiv.org/abs/1810.03118). The [finite date theorem](RECOVERY.md) gives more detailed antecedents in array inference and constant-modulus separation. The candidate contributions here are the finite reduction to a zero-divergence problem, the diagonal deletion rule even with a larger competing system, and the matching six-level history split. This is a written proof. The date recovery for two rationally independent frequencies uses the cited Lean results. The [algebraic theorem](ERASED.md) is a separate route to longer records.

[FIFTH](FIFTH.md) resolves one part of the equal-diagonal issue. A fully visible ten-level cycle can remain invisible to **all** fourth moments and still change a three-answer record. That pair is related by reversal. An enlarged pair changes the internal survival probability too, but the first vectors no longer see every level. The stronger question combining full visibility with a change of that survival curve remains open here. A second question is quantitative. The linear inversion becomes poorly conditioned as the diagonal differences along the relevant edges approach zero. A stability theorem should use the singular value on the actual cycle space, since tiny differences on bridges need not matter.
