# What a fourth static moment can identify about time

The first-vector orbit of a binary measurement fixes the magnitudes of the excitation frequencies. The signs still matter. Could the same readings have come from a device whose prepared state is at the bottom of the spectrum? Could they require an excited state? If both signs are possible, how much freedom remains in the spectrum?

Here is a case with an exact answer. It uses **no timed input** beyond the static data of [ORIGIN](ORIGIN.md). A third moment restricts the missing signs to a line segment. A fourth determines the location on that segment up to reversing every sign. Even an infinite stationary competitor with arbitrary extra frequencies must obey this conclusion. The key number is the zero-frequency part of a **second** Gram kernel extracted from the fourth moments. The full test below also decides existence. It does not assume the supplied fourth tensor comes from a device.

## 1. Assumptions and results

Use the setup of [ORIGIN, sections 1–2](ORIGIN.md). We have the complete labels and the moments of real linear combinations through degree three, and optionally degree four. Require all preliminary checks including the simple occupied eigenline condition (1) there. Include any fourth data in the symmetry check. Let $K,g,v=pg+y,R_t,J_k,w_k,\omega_k,m=p(1-p)$ be as in that study. In particular $w_k>0$ are weights and $g$ has norm one. The real orthogonal maps $R_t$ are measured in any of the resulting units.

Assume the real degree-three test passes, with $A$ unique. No additive resonance among the positive frequencies is a sufficient condition for uniqueness. Here is the extra hypothesis,
$$
                 \operatorname{rank}(A-A^2)=1 .                  \tag{1}
$$
This holds for a ground reference where the complex span of $g$ and the first projected vectors is the entire Hilbert space. In that case only $ig$ is missing over the reals. It also holds for other systems. Test (1) on the recovered matrix, independently of any preferred explanation.

**Conclusions.**

1. The achievable imbalances $s_k$ in the two weights $w_k(1\pm s_k)/2$ at $\pm\omega_k$ form a single line segment through zero, possibly a point. A linear solve and one matrix norm give both endpoints. This includes exact realization of every interior point with the same signed frequencies and a simple occupied line.
2. If the fourth tensor is supplied and compatible, only $s$ and $-s$ remain. We give a formula for them, all compatibility checks, and a construction. If the fourth tensor passes with a particular number $d_0=1$, it also determines the entire reachable clock up to an overall conjugation and the choices of time coordinates. There is a ground account exactly in the special case where the recovered signs all saturate on the same side.
3. For a fully visible reference on which (1) holds, where the real span of $g,v_t$ is exactly the orthogonal complement of $ig$, $d_0=1$ necessarily. A second account with additional unused levels cannot change any ordered prediction. Absolute frequencies may repeat as differences between levels. The uniqueness of $A$ is essential to this reasoning. [FIFTH](FIFTH.md) gives examples outside the hypotheses.

The simple occupied line is material. With extra directions at the prepared energy, averaging a hidden vector can leave a fixed component perpendicular to both $g$ and $ig$. Then its squared norm need not identify the amount of sign mixing.

## 2. A real projection with one additional coordinate

Factor $A-A^2=bb^\top$ over the reals. The sign of $b$ is arbitrary but must be used consistently. Since $0\le A\le I$, $Ag=v$ and $(v,g)=\|v\|^2=p$, one has $(b,g)=0$ and $Av=v$. There is exactly one eigenvalue $\lambda$ of $A$ in $(0,1)$, and $Ab=\lambda b$. Write $r=1-\lambda$. Then $\|b\|^2=r(1-r)$ and $(b,y)=0$. Do **not** initially set $r=p$. Define $E=K\oplus\mathbb R e$ and
$$
      P=\begin{pmatrix} A & b\\ b^\top & r \end{pmatrix},
                     \qquad P^2=P=P^\top .                     \tag{2}
$$

In any realization, with complex structure given by multiplication by $i$, consider the real compression to $K$. The omitted part of the actual projection applied to $x\in K$ has squared norm $(x,(A-A^2)x)=(b,x)^2$. Thus it is $(b,x)h$ for a **single real unit vector** $h\perp K$, obtained by taking $x=b$ and normalizing. Idempotence forces the action on $h$ to be $b+rh$. Consequently $E$, with $e$ represented by $h$, is a real reducing subspace for the projection at zero. Its action there is exactly (2). The analogous vector at $t$ is $h_t=U_t h$, with $b_t=R_t b$.

### The third-moment line segment

Orthogonally compress multiplication by $i$ to $E$ in the real inner product and denote the resulting skew contraction by $M$. The real projection reduces $E$, so $MP=PM$. Its upper left block $D$ commutes with all $R_t$ by invariance of $K$. It annihilates $g$. Thus
$$
 M=\begin{pmatrix}D&l\\-l^\top&0\end{pmatrix},\qquad
 D|_{V_k}=s_kJ_k,\qquad Mg=c e,\qquad c=-(g,l)=(ig,h).           \tag{3}
$$
Applying commutation to $g$ and then restricting to the upper left block gives
$$
                 D y=c b,\qquad A D-D A=l b^\top+b l^\top .      \tag{4}
$$
When $c=0$, the first equation and cyclicity force $D=0$. The second forces $l=0$ by applying to $b$ and taking the scalar product with $b$. Hence $M=0$.

For a nonzero possibility solve the **linear system** (3) with $c=1$ and $MP=PM$, dropping the norm constraint. Denote a solution by $L$, its upper left block by $D_*$, the multipliers on the planes by $\rho_k$ and its last column by $l_*=-g+\eta$. There is at most one solution by the preceding zero argument. For a direct construction check
$$
   \rho_k J_k y_k=b_k,\qquad
   l_*=(A D_*-D_* A)b/\|b\|^2,                                   \tag{5}
$$
where $b_k$ is the projection onto $V_k$. The formula uses $(b,(A D_*-D_* A)b)=0$ since $b$ is an eigenvector. Check all the commutation equations afterwards. For a solution $(v,l_*)=-r$, so $(y,\eta)=p-r$. The choice $c=1$ in this linear solve is a normalization only. Physical attainability with $c=1$ requires the norm test too.


**Exact range.** If the normalized solve fails, the only possible $s$ is zero. Otherwise
$$
         \boxed{s_k=c\rho_k,\qquad |c|\le\frac1{\|L\|}.}           \tag{6}
$$
In particular the lower bound (6) in [ORIGIN](ORIGIN.md) simplifies to $1/2-|\sum w_k\rho_k|/(2m\|L\|)$.

To prove attainability, take any such $M=cL$, or $M=0$, on the finite-dimensional real $E$. Embed $E$ isometrically over the reals in a complex Hilbert space using the complex Gram form $I-iM$ and quotienting the null space. Positivity follows from $\|M\|\le1$. The real projection $P$ descends complex linearly to an orthogonal projection since $MP=PM$. The rotations on $K$ act unitarily on its complex span since they preserve $I-iD$. On any remaining orthogonal complement give the group an arbitrary nonzero positive frequency compatible with the period. The occupied line is simple. The compression to $K$ is the required $A$, and the first vectors have the claimed weights. This gives the same data through degree three. There is no condition yet on the Gram matrix of the hidden translates $h_t$.

If $|c|=1$ is allowed, $L$ has norm one since $Lg=e$. Then $l_*=-g$, so $r=p$, and (5) implies $\sum w_k\rho_k^2=p(1-p)=\sum w_k$. Each $|\rho_k|\le1$ by the norm bound, hence every $|\rho_k|=1$. The signs need not be equal across planes.

## 3. Recover a second kernel from the fourth tensor

Use the identity coefficient convention of [ORIGIN](ORIGIN.md) and put $A_z=z_*I+\sum_x z_x A_x$, $A_{f(t)}=R_t A R_t^*$. In every realization
$$
       Q_z^2 g = A_z v_z+\sum_x z_x(b_x,v_z)h_x ,
$$
where $b_{f(t)}=b_t$, $h_{f(t)}=h_t$. The first part lies in $K$ and the second is real-orthogonal to $K$. A period $T$ of the labels fixes $K$ and the projection at zero, hence also $h$. Consequently there must be a continuous even function $d$ with the same periods, $d(0)=1$, giving $(h_s,h_t)=d(t-s)$. It must be positive definite. The fourth check is the identity
$$
 m_4(z)-\|A_z v_z\|^2 =
 \sum_{s,t} z_s z_t (b_s,v_z)(b_t,v_z) d(t-s),                   \tag{7}
$$
where the sum is over actual labels, using a representative for each.

One can recover $d$ uniquely before doing the check. Use $Q_z=P_0+P_t$. With $k(t)=(b,v_t)$ the right side is
$$
           k(t)^2+k(-t)^2+2k(t)k(-t)d(t).                       \tag{8}
$$
Here $(b_t,v_t)=0$. The real trigonometric polynomial $k$ is not identically zero, since the $v_t$ together with $g$ span $K$, $b\ne0$ and $(b,g)=0$. Its zero set and the reflected zero set have no interval. Solve on their complement and require a continuous extension. Then check **all** of (7), positivity, normalization, evenness and periods. If any fails, there is no stationary realization of the required kind. No assumptions about unobserved dimensions have been made.

Let $d_0$ and $d_k$ be the masses at frequency zero and at absolute frequency $\omega_k$ of the real cosine measure of $d$. For instance,
$$
 d_0=\lim_{T\to\infty}\frac1T\int_0^T d(t)\,dt,\qquad
 d_k=\lim_{T\to\infty}\frac2T\int_0^T d(t)\cos(\omega_k t)\,dt .
$$
These limits follow by dominated convergence. There is also the following formula requiring **no dates** once the kernel is determined,
$$
          \boxed{d_0=\inf_\lambda \sum_{s,t}
               \lambda_s\lambda_t d(t-s)=c^2.}                    \tag{9}
$$
Use finite probability lists. To prove it, the fixed part of $h$ is precisely $c\,ig$ by simplicity of the occupied line and $h\perp g$. All convex averages preserve that component. Uniform time averages converge to it by the mean ergodic theorem and are norm limits of finite averages. Their squared norms tend to the zero-frequency cosine mass. This proves both equalities, including for continuous spectrum arbitrarily close to zero.

**Consequences.** If the normalized solve failed, require $d_0=0$ and take $s=0$. Otherwise the only possible imbalances are $s_k=\pm\sqrt{d_0}\,\rho_k$ with one common sign. The spectral information is now fixed up to reflection. If $d_0=1$, the $h_t$ coincide and $h=\pm ig$. The real space $K+\mathbb R h$ is then the entire underlying real space of the complex first-vector span. Indeed every $|\rho_k|=1$ by the end of section 2, so multiplication by $i$ stays inside each plane. This space reduces every question and the time group. Equation (2) gives the actual projection, and the two possible alignments give conjugate amplitudes and identical ordered probabilities. A ground clock occurs precisely when every relative sign is the same, after the common choice of orientation.


## 4. Full fourth-order existence and prediction test

Equation (9) gives a candidate $M=cL$. When the solve fails take $M=0$ and require $d_0=0$. In both cases check $\|M\|\le1$ and denote its upper left block by $D$ and its last column in $K$ by $l=-cg+\xi$. Thus $\xi=c\eta$ if the solve succeeded. Make the following calculation on each plane.
$$
 \begin{array}{ll}
 |s_k|<1:&\displaystyle a_k=\frac{\|\xi_k\|^2}{1-s_k^2},\\[4pt]
 |s_k|=1:&\text{require }\xi_k=0,\quad a_k=0 .
 \end{array}
$$
The remaining checks are just
$$
                        \boxed{d_k\ge a_k\qquad(1\le k\le n).}    \tag{10}
$$
These checks are in addition to (7) and the kernel tests, including $c^2=d_0$. They are unchanged by the sign convention for $b$.

**Theorem.** The conditions through (10) are necessary and sufficient, with arbitrary extra discrete or continuous spectrum allowed. Define
$$
 q(t)=d(t)-d_0-\sum_k a_k\cos(\omega_k t),\qquad r_0=q(0).        \tag{11}
$$
The complete fourth tensor fixes the probabilities of **all** ordered experiments precisely when $r_0=0$. Otherwise some length-three probability varies among compatible clocks. This criterion includes situations with $d_0<1$ but $r_0=0$.

### Proof by projection onto the complex first-vector span

Let $V$ be the complex span of the real $K$. It is the quotient with Gram matrix $G=I-iD$ from [ORIGIN](ORIGIN.md). Given either sign choice for $c$, the entire complex projection $a$ of $h$ on $V$ is known. Its column of inner products against the basis of $K$ is $-il$. Indeed the real parts vanish and $\operatorname{Im}\langle x,h\rangle=-(x,ih)$. Thus in formal coordinates solve
$$
                            G a=-i l.                            \tag{12}
$$
On the fixed line the solution is $icg$. On a plane with $|s_k|<1$, the inverse is $(I+i s_k J_k)/(1-s_k^2)$. The squared norm of that component, computed with $G$, is exactly $a_k$ because $(\xi_k,J_k\xi_k)=0$. On a saturated plane the range of $G$ contains no nonzero purely imaginary column in the chosen real basis. Thus $\xi_k=0$, and the vector in the quotient is zero there. This proves the formula, including at singular endpoints.

Write $a_t=U_t a$ and $z_t=h_t-a_t$. The latter vectors lie in $V^\perp$, which is invariant under translations. Their real Gram kernel is exactly $q(t-s)$, since the real autocorrelation of any vector in the plane's complexification is its squared norm times the cosine. This proves necessity of (10) by nonnegativity of the cosine measure of $q$.

Conversely (10) removes actual positive submasses from $d$, so $q$ is positive definite and has no mass at zero. Write its positive-frequency cosine measure as $\nu$ on $(0,\infty)$. At each frequency split this mass arbitrarily between the two signs, measurably. Call the resulting measure on the signed line $\sigma$. Take $V\oplus L^2(\sigma)$, with $U_t$ acting on the second summand by multiplication by $e^{-itx}$, and put $z_t(x)=e^{-itx}$. Then $h_t=a_t+z_t$ has exactly the required real Gram matrix. All the frequencies of $\nu$ respect any period since $q(t)=q(0)$ at a period. The ground line at zero remains simple.

The real $K$ and $h_0$ have complex Gram matrix $I-iM$ by construction. The projection (2) therefore descends to an orthogonal projection on $V+\mathbb C z_0$ exactly as in section 2. Extend it by **any** orthogonal projection on the orthogonal complement and translate it by $U_t$. Extra spectral dimensions, if desired, can have nonzero frequencies respecting the period. This realizes every required tensor by (7). It also accounts for all the freedom needed below. In every realization the complex span of $K,h_0$ reduces the first question, even though it may not reduce the time group.

If $r_0=0$, $V$ itself reduces both the projection and the time group. Equations (2), (5), (9) and (12) determine all operators on it. The sign choices conjugate everything, giving identical probabilities. Conversely assume $r_0>0$. Split $\nu$ equally between signs, giving real inner products $\langle z_s,z_t\rangle=q(t-s)$. Choose dates $i,j$ with $\gamma=(b_j,v_i)\ne0$. Then
$$
                      P_j P_i g=A_jv_i+\gamma h_j .
$$
For the last setting $s$, the part outside $V+\mathbb C z_s$ has squared norm
$$
                 \gamma^2\left(r_0-\frac{q(j-s)^2}{r_0}\right).   \tag{13}
$$
Use either zero or the identity on this complement. The two clocks still agree through degree four and their probabilities of $+++$ differ by precisely (13). A suitable $s$ makes it positive. Otherwise continuity and $q(0)=r_0>0$ would give the constant $q=r_0$, contradicting absence of mass at zero. This proves the equivalence.

The same argument clarifies the ground test. If $s_k=1$ for all $k$ then every $\xi_k=0$. The last column equation gives $r=p$ since $c\ne0$ and $l=-cg$. Now $Dy=cb$ and $\|b\|^2=m$ imply $c^2=1$. Thus $d_0=1$ and the construction is a ground clock. The negative endpoint is its conjugate. No hidden opposite-side spectrum is required.

## 5. Sharp range for a specified third answer

The two choices in (13) already prove nonuniqueness. For a **specified** triple they need not give the entire attainable interval. The real kernel leaves open an imaginary overlap. Its exact cost is one scalar minimization and one scalar maximization.

Take $r_0>0$ and dates $i,j,s$. Keep the previous $\gamma$, and set
$$
 x=A_j v_i+\gamma a_j,\qquad u=z_s/\sqrt{r_0},\quad
 Q=q(j-s),\qquad B=\int_{(0,\infty)}|\sin((j-s)\omega)|\,d\nu(\omega).
$$
Let $P_s^0$ be the determined restriction of the last projection to $V+\mathbb C u$, obtained by sending $h_s$ to $a_s+\sqrt{r_0}\,u$ in the translated version of (2). This description of $P_s^0$ in fixed coordinates is independent of how we split the residual measure. Put
$$
 F(b)=\left\|P_s^0\left(x+\frac{\gamma(Q+ib)}{\sqrt{r_0}}u\right)\right\|^2,\qquad
 G(b)=F(b)+\gamma^2\left(r_0-\frac{Q^2+b^2}{r_0}\right).
$$
Then the attainable probabilities of $+++$ are **exactly**
$$
                 \boxed{\left[\min_{|b|\le B} F(b),\
                              \max_{|b|\le B} G(b)\right].}        \tag{14}
$$
The lower function is convex and the upper one is concave since $\|P_s^0 u\|\le1$. Endpoints and any interior vertex suffice. The opposite choice of $c$ conjugates the fixed data and exchanges $b$ with $-b$, leaving the interval unchanged.

To prove sharpness, $\langle z_s,z_j\rangle=Q+ib$ has exactly the indicated range. Choose the sign at each frequency to align its sine, reverse all the choices for the other endpoint, and mix to obtain intermediates. These choices may depend on the triple being bounded. The part orthogonal to $V+\mathbb C u$ has squared norm $G(b)-F(b)$. Its contribution can be any fraction of that number by choosing the complementary projection. If needed add one orthogonal direction at a permitted positive frequency and project on a line at the required angle. This changes no earlier data. For fixed $b$ the full interval is therefore attainable. The image of the connected rectangle $[-B,B]\times[0,1]$ by $(b,t)\mapsto F(b)+t(G(b)-F(b))$ is the full interval (14). This is a marginal prediction result. Choices optimizing different triples need not agree.


## 6. A case in which three, four and further answers give different information

Let $K$ have orthonormal basis $g,x_1,J_1x_1,x_3,J_3x_3$, with frequencies 1 and 3. Take the entire circle of translates under (2) of [ORIGIN](ORIGIN.md) and
$$
  p=\tfrac12,\quad y=(x_1+x_3)/\sqrt8,\quad v=pg+y,\quad
  b=J_1x_1/2,\quad A=2(vv^\top+bb^\top).
$$
Use these to specify the first three moments by the real Gram matrix and (4) of that study. The skip label is included. The metric is continuous and injective on the circle, and translations preserve all the data. There are no additive resonances. Hence $A$ is uniquely determined. Direct multiplication gives $A-A^2=bb^\top$ and $r=1/2$. The normalized skew solution has
$$
       \rho_1=\sqrt2,\quad \rho_3=0,\qquad
       \eta=(x_1-x_3)/\sqrt2,\qquad \|L\|=\sqrt3 .
$$
Indeed $P=2[vv^\top+(b+e/2)(b+e/2)^\top]$. The skew map $L$ takes $v$ to $b+e/2$ and the latter to $-v$, so it commutes with $P$. It has rank four, since $D_*$ has rank two and $Lg=e$. Its squared Frobenius norm is eight. One rotation plane has speed one and the other therefore has speed $\sqrt3$.

Every compatible third-order account must put at least
$$
                    \frac12(1-1/\sqrt6)=0.29587585\ldots
$$
of the **centered spectral mass** on each side of the prepared energy. There is no ground explanation. This number is not the probability of a negative absolute energy. It refers to energy measured relative to the occupied level after the question creates a component orthogonal to $g$.

Now supply any of the following fourth tensors by (7). The table gives the weights of the second kernel on the indicated cosine modes. Each is compatible and has the same lower data.

| $d_0$ | $d_1$ | $d_3$ | $d_5$ | $\lvert s_1\rvert$ | $s_3$ | $r_0$ | Consequence |
|---:|---:|---:|---:|---:|---:|---:|---|
| $0$ | $0$ | $0$ | $1$ | $0$ | $0$ | $1$ | Both frequency pairs are balanced. |
| $1/4$ | $1/4$ | $1/8$ | $3/8$ | $1/\sqrt2$ | $0$ | $3/8$ | The smaller side is fixed but ordered predictions still vary. |
| $1/3$ | $1/2$ | $1/6$ | $0$ | $\sqrt{2/3}$ | $0$ | $0$ | All ordered probabilities are fixed despite $d_0<1$. |

In the middle row choose $c=1/2$ and ask at $\pi/2,0,\pi/2$. Then $\gamma=-1/(4\sqrt2)$, $Q=0$, $B=3/8$. Direct substitution in (12) and (14) gives
$$
 F(b)=\frac{45}{512}-\frac{\sqrt2}{64}b+\frac{b^2}{48},\qquad
 G(b)=\frac{51}{512}-\frac{\sqrt2}{64}b-\frac{b^2}{16}.
$$
The minimum uses $b=3/8$ and the maximum $b=-\sqrt2/8$. Thus the probability of $+++$ is exactly constrained to
$$
        \left[\frac{93-6\sqrt2}{1024},\frac{13}{128}\right]
              =[0.0825339\ldots,0.1015625] .                     \tag{15}
$$
The range is wider than the $3/256$ obtained from (13) alone. Ignoring an imaginary overlap would give an incorrect sharp bound. The zeros of $k(t)$ introduce no numerical division in this example when one uses (7) directly. In general the continuation in (8) can be unstable near such zeros.

## 7. A change in one physical assumption

Allow a higher-dimensional eigenspace at the occupied energy while keeping the same input tests, including the absence of an extra fixed component of the **first** centered vector. Then (9) weakens to $c^2\le d_0$. This is exact. In the construction in section 4 simply leave the unused mass $d_0-c^2$ at zero in the residual measure. There is a new fixed vector orthogonal over the complex numbers to $g$ if this difference is positive.

For a successful normalized solve, the full fourth-order range of $c$ under this relaxed condition is precisely
$$
 c^2\le d_0,\qquad c^2\|L\|^2\le1,\qquad
 c^2(\|\eta_k\|^2+d_k\rho_k^2)\le d_k\quad\text{for all }k .      \tag{16}
$$
The last inequalities include the singular endpoints. For a failed solve only zero is allowed. In particular a symmetric two-sided spectrum always remains compatible through order four under this relaxation whenever the data pass. The condition that the occupied line be simple does real work. In the middle example it changes a continuum of allowed imbalances into two conjugate values.


## 8. Verification, extensions and limits of the conclusion

* [LineSpill](ModularTime/LineSpill.lean) proves that every omitted column is determined by a common unit direction for each setting. [LineFourth](ModularTime/LineFourth.lean) recovers the real kernel from fourth moments on pairs. [LineMinimum](ModularTime/LineMinimum.lean) identifies the infimum of finite probability averages using the minimum-norm point of the closed convex hull. [LineTurn](ModularTime/LineTurn.lean) and [LineSigns](ModularTime/LineSigns.lean) prove joint sign agreement for transitive symmetries with the stated fixed-space condition. This argument requires no time parameter for the symmetries. [LineOrdered](ModularTime/LineOrdered.lean) proves all ordered probabilities agree at saturation. [LineStable](ModularTime/LineStable.lean) gives a linear stability estimate.
* Formal input includes the common real compression and its factors. Kernel recovery uses density of active pairs and continuity. The degree-three solve, the general complex existence and residual test, and the interval optimization are written arguments. [The calculation](verification/hidden_line.py) checks the example in exact arithmetic, constructs the physical endpoint devices, and compares the moment identities on 1,650 further random combinations in 150 realizations including degenerate occupied levels. The prior-work boundary for the input and the general inverse problem is in [ORIGIN](ORIGIN.md#4-how-this-relates-to-earlier-results).
* [FOURTH-RECORDS](FOURTH-RECORDS.md) quantifies the remaining uncertainty over long records and different amounts of feedback. [HARMONICS](HARMONICS.md) asks which further static moments determine the signs of energies outside the first complex span. In that example even real ordered moments through five leave a sign free. None of these statements assumes an observer experiences an event simply because the state admits a time parameter.

