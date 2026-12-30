# Predicting a whole history from noisy parity measurements

Suppose we keep [only one parity bit per batch](ERASED.md). Erasing the individual answers and their order clearly reduces the raw data. Does this loss necessarily reduce the length of the histories we can predict?

**Candidate theorem.** For a finite-dimensional reference passing a rank test below, all the prediction bounds in [REPEAT](REPEAT.md) and [SYMMETRY](SYMMETRY.md) survive, including their powers of the calibration error. The rank test holds generically for clocks with sufficiently independent phases. In particular it holds on the [fixed five-level example](FEEDBACK.md) which attains the rates. A polynomial identity in real vectors gives a way to certify the test without a model for the rival.

For probabilities accurate to $\epsilon$ in the parity experiment of lengths one through four, the total variation distance for the entire future record is at most
$$
       \min(1,C\epsilon L^2),\qquad L=\sum_j\sqrt{m_j},             \tag{1}
$$
where $m_j$ are the numbers of fixed choices between opportunities for feedback. If the competitor has at most the reference dimension and uses a pure source, replace $L^2$ by $L$. The same improvement holds with a mixed source in that dimension if there is no conjugation commuting with all the reference tests. See [SYMMETRY](SYMMETRY.md) for the more precise statement.

These are guarantees at a **given probability error**. They do not say the number of preparations needed to estimate the entries is the same. A finite experimental design can use the count lists from [ERASED, section 1](ERASED.md#1-information-in-the-parity-bit). With an infinite family of settings it suffices for the proof to have a uniform error on such lists formed from any four settings or fewer. To use the bounds on an untested setting requires additional assumptions.

## 1. The rank test

Take the finite reference, spanning condition and uniform anchor condition from [REPEAT](REPEAT.md#1-calibration-and-the-role-of-the-reference). Write $V=g^{\perp_{\mathbb C}}$, regarded as a real space of dimension $k=2d-2$ for complex Hilbert dimension $d$. Let
$$
 Jx=ix,\quad \omega(x,y)=(Jx,y),\quad
       P_i g=p_i g+x_i,\quad p_i=\langle g,P_i g\rangle,\quad x_i\in V .
$$
Actual settings have $\inf_i\|x_i\|>0$ by the anchor condition. Include the identity as a separate dummy. We use a finite subset of actual labels to test the following condition on **real homogeneous quadratic vector polynomials** $B:V\to V$.
$$
 \boxed{\ \begin{array}{l}
 (x,B(x))=0\text{ for every }x,\quad B(x_i)\in\mathbb R Jx_i
          \text{ for each selected }i\\[2pt]
 \qquad\Longrightarrow\quad B(x)=\ell(x)Jx
              \text{ for some real-linear functional }\ell .
 \end{array}\ }                                                    \tag{2}
$$
No diagonalization of the competing tests is needed. For $k\ge2$ the tangent fields on the first line have dimension $k(k^2-1)/3$: subtract the dimension of cubics from $k$ times the dimension of quadratics, since each cubic monomial is divisible by a variable. Fields on the second line have dimension $k$. Each nonzero $x_i$ imposes at most $k-2$ independent constraints. Thus the required rank is
$$
                 D=k(k^2-4)/3 .
$$
When $k=2$ the condition is automatic. For $k>2$ at least $\lceil k(k+2)/3\rceil$ settings are needed for this rank test alone.

## 2. From parity errors to third-order entries

Use primed symbols for the rival, purifying its source if necessary. For corresponding real combinations of the labels, including the identity, put
$$
 q(A;B,C)=(B'g',A'C'g')-(Bg,ACg).
$$
The form is symmetric in its last two arguments. Write $r$ for $\epsilon$ plus the supremum of $|q|$ on individual settings, including the dummy. Normalize all auxiliary combinations to bounded coefficient $\ell^1$ norms, allowing constants depending only on the reference and the chosen finite basis. Every $O$ constant below has this convention. For $\epsilon\le1$, $r$ is bounded absolutely. Set
$$
                      \eta=\epsilon+\sqrt{\epsilon r}.
$$
Our aim is to prove $r=O(\eta)$; this forces $r=O(\epsilon)$. Treat $\epsilon>0$ first.

**What is already accurate.** The measured moments after shifting, scaling and polarizing have error $O(\epsilon)$ by [the finite design](ERASED.md). Thus all real first-vector Gram entries have this error. Also
$$
 \begin{split}
 q(A;B,C)+q(B;C,A)+q(C;A,B)&=O(\epsilon),\\
                         q(P_i;P_i,C)&=O(\epsilon).
 \end{split}                                                       \tag{3}
$$
The first is the symmetric cubic, the second idempotence. Any slot occupied by $I$ costs only $O(\epsilon)$. Fourth moments for $P_i+P_j$ fix $(P_iP_jg,P_jP_ig)$ to $O(\epsilon)$. Indeed all terms in the expansion besides twice this cross term use the first-vector Gram matrix or a repeated index in (3). This step uses no inversion involving different triples.

**Where the missing direction can enter.** Let $Z$ be a bounded combination with $Zg=0$. For $A,B$ ordinary combinations we claim, with one common real-linear functional $t$ on these null combinations, that
$$
 \begin{split}
 q(A;B,Z)&=t(Z)\omega(x_A,x_B)+O(\eta),\\
 q(Z;A,B)&=O(\eta),
 \end{split}                                                       \tag{4}
$$
where $Ag=p_Ag+x_A$. We know $\|Z'g'\|=O(\sqrt\epsilon)$ by the quadratic moment. For $r$ above a fixed small threshold take $t=0$ and this estimate suffices, using (3) for the second line. For small $r$, apply **only the Gram construction** in [REPEAT, section 2](REPEAT.md#2-a-linear-bound-on-the-inferred-compression) with error $O(r)$. That construction uses exactly the first-vector Gram entries, the entries bounded by $r$, and the reversed pair above. It gives an isometry $W$ with $Wg=g'$, compression error $O(r)$ and
$$
                 A'B'g'=WABg+O(\sqrt r).
$$
The last assertion follows by applying the one-step intertwining bound twice and taking linear combinations. Moreover the construction starts by orthonormalizing an actual basis of $K=(ig)^{\perp_{\mathbb R}}$ from the input vectors. All the primed basis vectors have inner product $O(\epsilon)$ with $Z'g'$ by the Gram observation. The coefficients in this orthonormalization stay bounded, so the projection of $Z'g'$ into $WK$ has norm $O(\epsilon)$. Its inner product with $WABg$ is therefore $t(Z)(ABg,ig)+O(\epsilon)$, for $t(Z)=(Z'g',Wig)$. Since $(ABg,ig)=\omega(x_A,x_B)$ this proves the first line. Antisymmetry and (3) prove the second. This argument does not assume that the competing ambient complex structure preserves $W$.

**Reduction to a quadratic field.** Choose a fixed real-linear assignment $x\mapsto T_x$ of bounded combinations on bounded sets with $T_xg=x$, possible by visibility and the identity. Write
$$
 P_i=p_iI+T_{x_i}+Z_i,\quad t_i=t(Z_i),\qquad G(x;y,z)=q(T_x;T_y,T_z).
$$
Equations (3)–(4) imply
$$
 q(P_i;P_j,P_l)=G(x_i;x_j,x_l)+t_j\omega(x_i,x_l)+t_l\omega(x_i,x_j)+O(\eta).
                                                                    \tag{5}
$$
The formula allows any slot replaced by $T_y$ with vector $y$ and coefficient $t=0$. The fully symmetric part of $G$ is $O(\epsilon)$ by (3). Subtract it, writing $G_0$ for the remaining form. There is a unique quadratic $B$ with
$$
            (B(x),y)=G_0(x;x,y),\qquad (B(x),x)=0.
$$
Use (5) and (3) with slots $P_i,P_i,T_y$. Uniformly
$$
                          B(x_i)+t_iJx_i=O(\eta).
$$
Apply the rank test to the distance from $B$ to its kernel. A fixed finite matrix has a bounded inverse on a complement of its kernel. Thus $B(x)=\ell(x)Jx+O(\eta)$ on the unit ball. Since actual $\|x_i\|$ are uniformly bounded below, $t_i=-\ell(x_i)+O(\eta)$ for **every** actual label, including those outside the finite test.

A form $G_0$ symmetric in its last two slots is determined by $G_0(x;x,y)$. Indeed polarization gives $G_0(x;z,y)+G_0(z;x,y)$ and the three pairwise sums determine each entry. The form giving $\ell(x)Jx$ is
$$
           \ell(y)\omega(x,z)+\ell(z)\omega(x,y).
$$
Consequently this is $G_0$ to $O(\eta)$. The two terms cancel the two $t$ terms of (5), proving $r\le C(\epsilon+\sqrt{\epsilon r})$. Absorb half of $r$ by $C\sqrt{\epsilon r}\le r/2+C^2\epsilon/2$. The resulting linear bound also holds at zero error by using arbitrarily small positive upper bounds.

Now use the same Gram construction with error $O(\epsilon)$ followed by the [fixed block and feedback estimates](REPEAT.md#3-one-fixed-block). This proves (1) and the dimension refinements, since they use the same compression estimate. At exact equality the recovered Gram entries give the real isometry of [THREE](THREE.md) and the common scalar for complex amplitudes. No independent error is charged for the number of unseen levels.

## 3. Generic stationary clocks pass the test

For a visible pure ground orbit with rationally independent positive energies, the excited vector $x_t$ is dense in a product of $d-1$ circles of positive radii $r_a$. Suppose the left side of (2) holds everywhere on this orbit. By continuity it holds on the torus. Write complex coordinates $x_a=r_a e^{i\theta_a}$ and $B_a(x)=i x_a f(\theta)$ for one common real scalar. The quotient using any one component is a finite Fourier series since $r_a\ne0$.

The frequencies of a quadratic on the torus have integer $\ell^1$ norm zero or two. For every frequency $m$ of $f$, both $m+e_a$ and $m-e_a$ must be such frequencies, by the formula for $B_a$ and the reality of $f$. The greater of these two norms is $\|m\|_1+1$. Thus $\|m\|_1=1$, with zero ruled out by parity. This makes $f$ the restriction of a real linear functional $\ell$. Subtract $\ell(x)Jx$ from $B$. The remaining homogeneous quadratic vanishes on the torus. In each component only the zero-frequency terms can cancel, so the remainder has the form $\sum_a c_a|x_a|^2$ for fixed real vectors $c_a$. Its inner product with $x$ vanishes as a polynomial on the whole space. Taking vectors in a single coordinate plane kills the component of $c_a$ in that plane. Taking two coordinate planes and varying one magnitude then kills every other component. This proves (2).

A finite subset already has rank $D$, by finite dimensionality. For $k>2$ at most $D$ points are needed by successively increasing the rank. A nonzero analytic minor shows that $D$ generic dates suffice. This is a loose bound. For a full orbit choose finite anchors for the other conditions as in [REPEAT](REPEAT.md). For a finite list also require enough generic dates to span and connect. The proof is a sufficient condition. Dependence of frequencies can make this argument fail.

### Exact smaller samples

The [minor certificate](verification/parity_minor.py) shows the dimension lower bound on this particular test is achieved for the following numbers of generic labels with independent positive energies.

| Complex dimension | $k$ | Rank $D$ | Settings | Choice of squared radii |
|---|---:|---:|---:|---|
| 3 | 4 | 16 | 8 | Equal |
| 4 | 6 | 64 | 16 | Equal |
| 5 | 8 | 160 | 27 | Equal or the fixed clock of FEEDBACK |
| 6 | 10 | 320 | 40 | Equal |
| 7 | 12 | 560 | 56 | Equal |

Here is why the integer computation certifies a claim about actual dates. Use normalized coordinates $z$ on unit circles, with $x=Tz$ for the diagonal block scaling by $r_a$. Set $\widetilde B(z)=T B(Tz)$. The tangency condition is unchanged. The target direction is now $T^2Jz$, so only the ratios of the squared radii matter. For the [five-level construction](FEEDBACK.md#1-one-reference-and-its-competing-family) these are $1,1,2-\sqrt2,2+\sqrt2$, from the ground column in the energy basis.

For each cubic monomial make a basis of coefficient differences across the possible output coordinates. This is exactly the kernel of $B\mapsto x\cdot B(x)$. At each sample append a private scalar column for the direction $T^2 Jz$. The target rank now increases by the number of points. Use rational unit-circle points $((1-t^2)/(1+t^2),2t/(1+t^2))$ from the short deterministic integer sequence in the script. All denominators are invertible modulo $1009$, where $\sqrt2$ may be sent to $439$ since $439^2=2\bmod 1009$. Row reduction gives the full indicated rank and a square submatrix of that size whose rank is checked again. A zero determinant over $\mathbb Q(\sqrt2)$ would reduce to zero as well. Thus a minor is nonzero on the real torus. Phase density gives a nonzero minor at actual dates and analyticity then gives almost every date list. This also proves genericity in the radii by the same minor argument. These are reproducible arithmetic certificates, not Lean proofs.

The [numerical check on actual dates](verification/parity_rank.py) for the five-level example finds ranks 156 and 160 with 26 and 27 labels. The reflected [six-level example](SYMMETRY.md) gives only 304 of 320 with 90 sampled labels. This is not evidence for failure of the prediction bound in that system. It identifies where the sufficient test stops answering the question.

## 4. Sharpness, specificity and status

The lower bounds for [FEEDBACK](FEEDBACK.md) continue to work. Every parity distribution up to length four is obtained by binning word probabilities and averaging over settings. In the doubled example the derivative in the tilt at zero still vanishes and the second derivative is uniformly bounded, now for four factors and finitely many answers. The single tilted example has uniformly bounded first derivative. A fixed numerical rescaling of the tilt gives the same rates as before, while the five-level reference meets the rank test. The lower-bound policies use the full orbit. No claim is made that 27 fixed labels implement those policies at arbitrary accuracy. The purpose of the finite rank certificate is different.

The strategy comparison, the martingale estimate and their precedents are discussed in [REPEAT](REPEAT.md#5-earlier-results-and-checks). The measurement precedents are in [ERASED](ERASED.md#5-earlier-work-and-scope-of-the-claim). The part to check for priority here is specifically the **linear transfer from four noisy parity moments to ordered three-point entries** under (2), with no dimension assumption on the competitor. The proof above is analytic. A square-root estimate by itself would give worse prediction horizons.
