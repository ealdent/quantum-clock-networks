# A finite experiment for a proposed clock, without a bound on rivals

**A stronger count is available.** The [state-vector construction](RETURN-QUADRATIC.md) needs at most $\lfloor9d^2/4\rfloor+2$ probabilities. This note gives an independent design with explicit grid and arithmetic bounds. [Numerical checks](verification/return_test.py) compare every type of row against direct matrix products. In examples with $(d,m)=(3,5)$ and $(4,3)$ this algorithm selected 390 and 411 probabilities respectively, below the bounds 414 and 510 here. These numbers describe this algorithm alone.

Take a stationary reference with finite complex reachable dimension $d$. The rival is stationary with strongly continuous translations and can have arbitrarily many levels, unbounded energy or a degenerate prepared energy. Use translated projective questions and the final calibrated return test in [RETURN-TEST](RETURN-TEST.md). Here the settings have known real dates. The experiment is designed to **check a specified reference**. It is not an algorithm for finding an arbitrary unknown Hamiltonian from scratch.

**Theorem.** For any depth $m\ge2$ there is a finite list of no more than
$$
                          5r^2+r \ \le\ 5d^4+d^2
$$
joint probabilities, each using at most $m$ questions and the return test, that forces agreement of **every** complex amplitude through $m$ up to one conjugation. Here $r$ is the real dimension of the space of unnormalized all-yes density matrices through $\lfloor m/2\rfloor$, including the starting state. In particular $m=d$ suffices for the whole reachable clock when $d\ge2$, and this depth can be necessary. The number of probabilities is a sufficient count. It is not claimed optimal. With one question alone one needs only the return probability $p^2$ to determine the one-point amplitude.

All requested probabilities are of just two kinds, $A$ (all yes) and $B$ (first no, then yes), followed by yes to the return test. There is no coherent superposition of schedules. The proof uses exact equalities, including an irrational ratio of two time shifts. There is a fundamental instability if arbitrarily high frequencies are allowed. See section 4.

## 1. Certify the family of density matrices by all-yes returns

Put $k=\lfloor m/2\rfloor$. Use the real Hilbert–Schmidt space of self-adjoint operators, with $G=|g\rangle\langle g|$. Define
$$
    \mathcal U_t X=U_t X U_t^*,\qquad
    \mathcal P_t X=P_t X P_t,\qquad
    D_x=W_x G W_x^* .
$$
Each $\mathcal U_t$ is orthogonal, the group is strongly continuous on this space by finite-rank approximation, and each $\mathcal P_t$ is an orthogonal projection. $\mathcal U_t D_x=D_{x+t}$ by stationarity. Let $V_j$ be the real span of the $D_x$ with $|x|\le j$. Every $V_j$ is translation invariant. Choose $D_{x_i}$, $1\le i\le r$, a basis of $V_k$ adapted to this filtration, starting with $G$. In particular each $V_j$ has a basis among the words of length at most $j$ in this list.

Use $A$ to check the following scalar products. The notation $x+y$ for a real $y$ means shift every date by $y$. An inner product $(D_a,D_b)$ is exactly $A(b,a^{\rm rev})$. Pertaining to the empty list, $(G,G)=1$ is already known.

1. Check the Gram matrix $(D_{x_i},D_{x_j})$, at most $r(r+1)/2$ entries.
2. Choose any two nonzero shifts $h,h'$ of irrational ratio. For each shift $s$ check $(D_{x_i},D_{x_j+s})$, at most $2r^2$ entries.
3. Check $(D_{x_i},\mathcal P_0 D_{x_j})$ whenever $|x_i|+|x_j|+1\le m$. This inserts one extra question at zero between the two words. At most $r(r+1)/2$ entries are needed by symmetry.

Step 1 identifies a real isometry $W:V_k\to V'_k$ taking the basis to the corresponding primed vectors, with no surjectivity assertion yet. In step 2 all coordinates of the projected image of $\mathcal U'_s D'_{x_j}$ in this isometric copy are fixed. They give $W\mathcal U_s D_{x_j}$, which already has the entire norm by orthogonality of translations. There is no component outside the copy. Thus $W$ intertwines the two shifts. These preserve the finite-dimensional copy onto itself, so the inverse shifts also agree. Integer combinations are dense. Strong continuity gives agreement for every real shift.

For $|x_j|\le k-1$, step 3 checks every coordinate of $\mathcal P'_0 D'_{x_j}$. Again the projected value $W\mathcal P_0 D_{x_j}$ is the entire vector. Its norm squared is the tested diagonal entry, since $\mathcal P'_0$ is a projection. This proves intertwining on $V_{k-1}$, and on translating it gives every $\mathcal P_t$ there. Induct on the words to conclude
$$
                           D'_x=W D_x\qquad (|x|\le k).                              \tag{1}
$$
Thus $W$ is onto $V'_k$. Splitting a word into halves gives all of $A$ through $2k$. If $m=2k+1$, step 3 also gives the entire **compression** of $\mathcal P'_0$ to $V'_k$. Translate to any middle label and place the two known halves on its sides. This gives $A$ through $m$ without asserting invariance of $V'_k$ under the individual projections.

## 2. At most two more real matrices of information

It would be wrong simply to treat the post-no density as lying in the all-yes span. We instead use the weighted amplitude from [RETURN-TEST, equation (3)](RETURN-TEST.md#fixing-a-single-sign).

Work in the real basis of $V_k$. For each model there are two complex Hermitian forms on its **real** coordinate lists, obtained from the sesquilinear products
$$
 \begin{split}
  M_{\rm even}(X,Y)&=\langle Xg,Yg\rangle,\\
  M_{\rm odd}(X,Y)&=\langle Xg,P_0Yg\rangle .
 \end{split}
$$
In the rival use $WX,WY$ and its own preparation and projections. Each matrix has at most $r^2$ real parameters, also if the coordinate basis is nonorthogonal. These forms are independent of the length of the word. We do not need to reconstruct arbitrary entries that never affect the data.

For a word of length $n\le m$, translate the middle label to zero if $n$ is odd, and write it as $b,a^{\rm rev}$ or $b,0,a^{\rm rev}$ with equal half lengths. Let $z$ be its amplitude, $u$ the amplitude after deleting the first label and $w=z(a)\overline{z(b)}$. Then $M(D_a,D_b)=wz$ for the appropriate parity. With lower orders already matched including conjugation, the same known $w$ works for the rival. The check on $B$ at this word, given $A$, implies
$$
               \operatorname{Re}\big[\bar u\bar w\,(M'-M)(D_a,D_b)\big]=0.        \tag{2}
$$
Indeed the left side is $|w|^2\operatorname{Re}[\bar u(z'-z)]$. The equation holds even for a vanishing half amplitude.

Before doing the experiments, compute the following list of **real linear functionals** from the reference alone. For every length $2\le n\le m$, take the row on a pair of unknown Hermitian matrices formed by $\operatorname{Re}[\bar u\bar w\,N(D_a,D_b)]$, using the appropriate parity matrix $N$. In order of increasing length, keep rows only when they increase the real span of all previously retained rows. At each length take enough to span every row of that length together with the earlier ones. Request $B$ at precisely those retained words. At most $2r^2$ are needed **in total**.

Why the running span works is important. At a new length, align the rival on all shorter words. Its difference matrices satisfy every earlier row because the shorter amplitudes now agree. They satisfy the new retained rows by (2), hence every row at that length. The half-amplitude product is nonzero on a dense open set by analyticity of the reference and $p>0$. Thus the whole $B$ table at that length agrees by continuity. Apply the induction in [RETURN-TEST](RETURN-TEST.md#2-proof-at-every-depth) to recover the complex order too. If this is the first nonreal order, the common convention may be fixed now. Earlier amplitudes were real and all their equations are still valid. The extremes $p=0,1$ are trivial from $A$.

The total count is bounded by $r(r+1)+2r^2+2r^2=5r^2+r$. The sharp depth statement follows from [the dimension bound for products](BOUNDARY.md#6-a-sharp-length-for-determining-an-entire-orbit) and its lower examples. The calibrated return projection itself is always an additional intervention.

## 3. Finite choice of the rows

One does not have to certify a span by searching over a continuum. Let $\Sigma$ be the finite spectrum of the reference on the reachable space, $\Delta=\Sigma-\Sigma$, and write $j\Delta$ for a sum of $j$ copies of the set. Take a uniform grid of $|4\Delta|$ consecutive dates starting at zero, at spacing $a>0$ small enough for distinct frequencies in $4\Delta$ to have distinct phases at that spacing. When the spectrum is constant there is no contrast. A trigonometric sum with frequencies in $4\Delta$ is determined by this grid by Vandermonde inversion. Iterate in each independent variable.

For a word of fixed length a date in $P_t$ has frequencies in $\Delta$. In $D_x$ it has frequencies in $2\Delta$. Thus basis words in section 1 can be chosen from this grid by taking spans. In section 2 take the middle label to be zero at odd lengths. Each other variable enters one of $D_a,D_b$ with frequencies in $2\Delta$, one of the factors of $w$ with frequencies in $\Delta$, and at most once in $u$ with frequencies in $\Delta$. Real parts preserve the symmetric frequency set. So every entry of each row is determined on the grid as well. The real row span there is the full span since a real linear functional vanishing on the grid vanishes everywhere. Shifts for step 2 of section 1 may use $a$ and $\sqrt2 a$.

### Choosing the words without exponential enumeration

A direct real linear algebra algorithm also bounds the number of candidate words considered. For a nonempty half $b$, let $b^\circ$ delete its first setting and put $E_b=|W_{b^\circ}g\rangle\langle W_b g|$. When one more label $t$ is appended, both $D_b$ and $E_b$ evolve by $X\mapsto P_t X P_t$. The latter need not be self-adjoint. Write $J=I$ for an even word and $J=P_0$ for an odd word. Then
$$
                  \bar u\bar w=\langle E_b g,J D_a g\rangle .
$$
This follows from $D_a g=\overline{z(a)}W_a g$ and $E_b g=\overline{z(b)}W_{b^\circ}g$. Consequently every row in section 2 is real bilinear in the two features
$$
                        D_a\otimes_{\mathbb R}D_a,\qquad
                        D_b\otimes_{\mathbb R}E_b .
$$
Their ambient real dimensions are at most $d^4$ and $2d^4$. Start with all single grid letters and retain an actual word basis of each feature span. At the next length append each grid letter to each retained word. These images span all possible features at that length by linearity of each update on the tensors. Retain independent words and continue. At a given length it now suffices to combine the two retained bases and keep independent rows as in section 2. The $D$ basis in section 1 can be grown by the same procedure using just $D$.

Thus even the design stage uses polynomially many exact real linear algebra operations in $d,m$, since $|4\Delta|\le d^8$. This statement is about arithmetic with exact real inputs and exact rank tests. It does not bound bit complexity for arbitrary real spectra, the conditioning of the basis computations or the expected number of preparations.

## 4. What fails at finite precision

For any finite set of dates, one can move a nonzero frequency by arbitrarily large amounts almost invisible at every specified date. Consider just a two-level system with one equal-weight rank-one question and a stationary ground preparation. By the simultaneous phase recurrence in [MARKOV-SETTINGS](MARKOV-SETTINGS.md#4-no-uniform-certificate-with-finite-probability-errors), moving its gap from $\omega$ to $\omega+D$ leaves every entry of both tables within any given positive tolerance for a sequence of $D$ tending to infinity. At the lag $\pi/D$, the two all-yes two-question return probabilities instead approach $1/4$ and $0$. This excludes a uniform guarantee even on a compact future interval. A bound on the rival's energy or an appropriate tail condition would change the question.

Two calibrated shifts and the rank-one test do different jobs. The shifts prevent exact aliasing by unmeasured high frequencies. The final test and the extra first-no probabilities distinguish complex phases missed by ordinary records or by all-yes returns alone.

## 5. Prior work

Gram inversion on chosen preparations and effects appears in [linear gate-set tomography](https://arxiv.org/abs/1310.4492) and its [subsequent development](https://arxiv.org/abs/2009.07301). [Dimension estimation with a single probe](https://arxiv.org/abs/1702.03280) and [quantum device modelling](https://arxiv.org/abs/1910.02177) address related realization and identification questions. The proposed combination uses a calibrated extra projection and saturation of norms in a real density-matrix space, followed by an order-by-order test of just two forms. The claim is a finite certificate against arbitrary stationary dimension with the stated law of interventions. It does not self-test that law or give a robust procedure for unrestricted spectra.

