# Ground estimation on a finite clock with an arbitrarily high ceiling

**Candidate result.** In the [finite comparison](FINITE-CLOCK.md) the distinguished vector $g$ is the top eigenvector of a partial trace. The elementary perturbation bound on that trace has a factor equal to the dimension. Here is a different procedure whose guarantee remains linear in the error as the number of levels grows without bound. It only requires an estimated two-copy effect and one scalar tuning parameter. A nearby ideal clock need not be fitted.

Let $R$ be the comparison for weights $1,h,\dots,h$ in **any unknown common basis** on two copies of $\mathbb C^{N+1}$. Suppose $0<h\le1$, $Nh\ge1$. A measured effect $\widetilde R$ satisfies $\|\widetilde R-R\|\le\eta$ in operator norm. Compress it to the symmetric subspace, extending by zero. This is still an effect and the error cannot increase. Write
$$
         K_X(f)=(\langle f|\otimes I)X(|f\rangle\otimes I)
$$
for a unit $f$. For $0<b\le1/4$, set $\beta=1/2-b$ and choose any global maximizer
$$
       \boxed{\quad
       \widehat g\in\arg\max_{\|f\|=1}
                \operatorname{Tr}(K_{\widetilde R}(f)-\beta I)_+^3 .
              \quad}
 \tag{1}
$$
The subscript means retaining positive eigenvalues and replacing negative ones by zero. Eigenvalues near zero are discarded before adding. This prevents a large number of tiny errors at high energy from swamping the estimate.

If $\eta\le b/4$, $h\le b^4/16$, put $z=\sqrt{h/b^3}$. Every maximizer satisfies
$$
     \boxed{\quad
     (1/2-b-79z)\,d(g,\widehat g)
              \le (1/2+55z+8z^2)\,\eta ,
     \qquad d(g,f)=\sqrt{1-|\langle g,f\rangle|^2}.
             \quad}
 \tag{2}
$$
Only use this numerical bound when the coefficient on the left is positive. In particular for $b=\max(h^{1/5},4\eta)$ and $h,\eta$ sufficiently small,
$$
          d(g,\widehat g)\le [1+O(h^{1/5}+\eta)]\,\eta,
 \tag{3}
$$
uniformly over all ceilings $Nh\ge1$. One may use upper bounds for $h,\eta$ in tuning $b$. For a known sequence with $Nh\ge1$, $h\to0$, a fixed $b$ gives a linear estimate for sufficiently small $h$ and all $\eta\le b/4$. Section 5 gives a more useful bound for comparing **two ideal** presentations with possibly different fine spacings.

The rate linear in $\eta$ cannot be improved uniformly. A plane rotation of angle $\theta=\eta/4$ mixing the ground with one positive level moves the ground by $\sin\theta$. Conjugating the measurement by two copies changes it by at most $4\theta$. Present the unrotated measurement to any estimator. It is compatible with either model at error $\eta$, so one of the errors in estimating the ground is at least $\sin(\eta/4)/2$ by the triangle inequality for projection distance. I do not know the best leading constant. The large constants in (2) are sufficient conditions. The power $1/5$ in the correction is also not claimed optimal.

## 1. Why the upper edge of the spectrum is an issue

Write $A=K_R(g)$ in the model basis. It is diagonal with entries $1$ and $a_j=(2+h(j-1))^{-1}$ for $1\le j\le N$. Write $Y_v w=S^*(v\otimes w)$ where the columns of $S$ are the normalized vectors of constant total from [the finite construction](FINITE-CLOCK.md), including **all** totals through $2N$. Thus $K_R(v)=Y_v^*Y_v$ and $Y_v$ is a contraction for unit $v$.

For every unit $u\perp g$ we will use the dimension-independent estimates
$$
       X=Y_u^*Y_g,\qquad
       \operatorname{diag}X=0,\qquad
       \|X\|_2\le1,\qquad \|K_R(u)\|_2\le6 .
 \tag{4}
$$
The subscript 2 here is Hilbert–Schmidt norm, $\|T\|_2^2=\operatorname{Tr}T^*T$. The ordinary trace of $K_R(u)$ is not bounded uniformly. For the top level it contains the harmonic sum through $N$.

For $X$, a diagonal term would require $u$ to have a ground component. Taking the columns of $Y_g$ in turn gives
$$
     \|X\|_2^2=
       \sum_{i=1}^N |u_i|^2\left[a_i^2+
                          h\sum_{s=i+1}^N a_s^2\right]\le\tfrac14+\tfrac12 .
$$
Use the decreasing integral comparison with $(2+x)^{-2}$. This proves the first estimates in (4).

For the last estimate, split the columns $Y_u=[q\ \ B]$ into ground and positive. Then $\|q\|^2\le1/2$, $\|B\|\le1$. Stack the two row blocks of $B$ corresponding to totals at most $N$ and above $N$. Each block, up to reversals, omitted rows and zeros, has entries of the form
$$
             C_{n,k}=c_n v_{n-k}\quad(0\le k\le n),\qquad
             |c_n|\le1/\sqrt{n+1},\quad\sum_j |v_j|^2\le1 .
$$
Indeed for a low total $s\ge2$ put $n=s-2$, $k$ equal to the positive column index minus one. The squared coefficient is $h/(2+h(s-1))$. For a high total $s>N$ reverse **both** indices about $N$, so $n=2N-s$ and the squared coefficient is $1/(n+1)$. This second block matters even on arbitrarily fine lattices.

For row difference $d\ge0$,
$$
   |(CC^*)_{n,n+d}|^2\le
       \left(\frac{\sum_{j=0}^n |v_jv_{j+d}|}{n+1}\right)^2 .
$$
Apply the classical discrete Hardy inequality with squared norm constant four, sum over $d$, and count only the strictly upper triangle twice. The result is $\|C^*C\|_2^2=\|CC^*\|_2^2\le4(\sum_j |v_j|^2)^2\le4$, since the product $|v_j|^2 |v_{j+d}|^2$ is counted once at $d=0$ and twice otherwise. For the needed version of Hardy, let $x_j\ge0$ and let $m_j$ be the average of the first $j$ terms, with $m_0=0$. Then
$$
     2 x_j m_j=2j m_j^2-2(j-1)m_{j-1}m_j
        \ge (j+1)m_j^2-(j-1)m_{j-1}^2 .
$$
Sum through the last index and use Cauchy–Schwarz to get $\sum m_j^2\le4\sum x_j^2$. See also [Keller, Pinchover and Pogorzelski](https://arxiv.org/abs/1612.05913) [C331-18] for a strengthened inequality.

Thus $\|B^*B\|_2\le4$. The remaining blocks give
$$
        \|K_R(u)\|_2^2
          =\|q\|^4+2\|B^*q\|^2+\|B^*B\|_2^2
          \le\tfrac14+1+16=\tfrac{69}{4}<36 .
$$

The bound six in (4) leaves slack in the final constants. [HardyEdge](ModularTime/HardyEdge.lean) proves the discrete inequality and the estimate on each diagonal. [HardyRows](ModularTime/HardyRows.lean) proves the exact sum over diagonal differences and the bound four (theorem `triangular`). Identification with the entries of the two convolution blocks and the rest of the estimator argument are written proofs.

## 2. An eigenvector equation for the estimator

Write $f=\widehat g$, $K=K_{\widetilde R}(f)$, $\Omega=(K-\beta I)_+^2$ and $T=\operatorname{Tr}\Omega$. Define $B_{X,\Omega}$ by
$$
       \langle v,B_{X,\Omega}w\rangle
          =\operatorname{Tr}\Omega(\langle v|\otimes I)X(|w\rangle\otimes I).
$$
For every effect $D$,
$$
 \tfrac13\operatorname{Tr}(D-\beta I)_+^3
   =\max_{0\le P\le I}
       \left[\operatorname{Tr}P(D-\beta I)-\tfrac23\operatorname{Tr}P^{3/2}\right].
 \tag{5}
$$
Diagonalize $P$, use the scalar maximum in each direction and Jensen's inequality for $x\mapsto(x-\beta)_+^3$ in the eigenbasis of $D$. Equality holds for $P=(D-\beta I)_+^2$. Compactness gives a maximizer in (1). By (5), freezing the optimal $\Omega$ there, $f$ must maximize the remaining quadratic form. Consequently
$$
        B_{\widetilde R,\Omega} f=\lambda f,\qquad
        \lambda=\operatorname{Tr} \Omega K\ge\beta T .
 \tag{6}
$$
This argument needs no choice of a differentiable eigenbasis.

Choose the phase so that $f=a g+d u$, $a\ge0$, $d=d(g,f)>0$ and $u$ is a unit vector orthogonal to $g$. The case $d=0$ is immediate. Let $\Omega_0=(A-\beta I)_+^2$ and $T_0=\operatorname{Tr}\Omega_0$. By (4), $\operatorname{Tr}\Omega_0 X=0$. The symmetric support of both effects gives
$$
    \|B_{\widetilde R,\Omega}-B_{R,\Omega}\|
       \le\frac{\eta}{2}\big(T+\|\Omega\|\big).
 \tag{7}
$$
Indeed test on a unit $v$, diagonalize $\Omega$ and use
$\|P_{\rm sym}(v\otimes e_j)\|^2=(1+|\langle e_j,v\rangle|^2)/2$.
Testing (6) against $u$, subtracting the vanishing cross term, and using Hilbert–Schmidt Cauchy–Schwarz, we get
$$
      d\beta T\le \frac{\eta}{2}(T+1)
             +\|\Omega-\Omega_0\|_2+6d\sqrt T .
 \tag{8}
$$

## 3. Controlling the spectral weight

For self-adjoint $K,A$ the following bound holds without a gap between eigenvalues at the threshold.
$$
        \|\Omega-\Omega_0\|_2
             \le (\sqrt T+\sqrt{T_0})\,\|K-A\|
             \le (\sqrt T+\sqrt{T_0})(d+\eta).
 \tag{9}
$$
Take matrix elements from an eigenbasis of $A$ to one of $K$. The absolute divided difference of $(x-\beta)_+^2$ is bounded by $(x-\beta)_++(y-\beta)_+$. Equal eigenvalues give zero on the left entry. Apply the triangle inequality in the sum of squares, bounding row and column norms of $K-A$ by $\|K-A\|$. The last estimate uses the distance between the pure states on the first input, as in [the operator estimate](OPERATOR.md#2-identifying-the-ground-with-a-linear-error-bound).

At least $\lfloor b/h\rfloor+1$ positive-level eigenvalues of $A$ lie above or at $1/2-b/4$. This many levels exist by $Nh\ge1$ and the restriction on $h$. At $g$ the measured values can be smaller by at most $\eta\le b/4$. Thus the objective at the maximizer is at least $b^4/(8h)$. On the other hand $K\le(I+P_f)/2$ by symmetric support. Only one eigenvalue can exceed $1/2$. Its contribution to the objective is at most one, all others contribute at most $bT$ in total. Therefore
$$
           T\ge b^3/(16h),\qquad T_0\le 10 b^3/h .
 \tag{10}
$$
For the first inequality use $b^4/(8h)\ge2$. For the second, apart from the ground only $a_j>\beta$ contribute, which requires $(j-1)h<8b$. Each contributes at most $b^2$ to $T_0$.

Divide (8) by $T$ and apply (9)–(10). The coefficient $(\sqrt T+\sqrt{T_0})/T$ is at most $(4+16\sqrt{10})z\le55z$ and $6/\sqrt T\le24z$. This proves (2). For (3), $z\le b$ and $h\le b^5\le b^4/16$ once $b\le1/16$.

## 4. Checking a proposed estimate without solving a global optimization

For any proposed unit vector $f$ form $K,\Omega,T$ as above and set
$$
       e=\|(I-P_f)B_{\widetilde R,\Omega} f\| .
$$
If $T>0$, with $T_0$ computed from the nominal weights or bounded above, put $u_0=T^{-1/2}+\sqrt{T_0}/T$. The same argument yields
$$
  \boxed{\qquad
   \left(\beta-u_0-\frac6{\sqrt T}\right)d(g,f)
       \le \left(\frac12+\frac{\|\Omega\|}{2T}+u_0\right)\eta+\frac eT .
   \qquad}
 \tag{11}
$$
In fact $(I-P_f)B_{\widetilde R,\Omega} f$ is precisely the additional vector in (6), since $\langle f,B_{\widetilde R,\Omega} f\rangle\ge\beta T$. This gives a certificate whenever the left coefficient is positive. A candidate with too little weight earns no guarantee. Alternating the maximizations in (5) and (6) is one numerical search procedure. The objective cannot decrease under exact block maximization. There is no global convergence or computational efficiency claim.

## 5. A simpler bound between two ideal presentations

Use the same $N$ with possibly different weights $h,h'$ and set $\widetilde R=(V\otimes V)R_{h'}(V\otimes V)^*$, $f=Vg$. Put $A'=V A_{h'} V^*$ and $M_j=\operatorname{Tr} (A')^j$. Assume $h'\le h$ by interchanging the two presentations if needed. The trace moments of the unprimed $A$ are then no larger. This time take $\Omega=(A')^2$, $\Omega_0=A^2$. The weighted partial trace $B_{R_{h'},A_{h'}^2}$ is diagonal by conservation of total index. Its eigenvalue at the ground is $M_3$. Thus (6) holds with $\lambda=M_3$ by covariance, independently of any maximization. Also $\|(A')^2-A^2\|_2\le2\sqrt{M_2}(d+\eta)$. Using the actual value $\sqrt{M_4}$ for $\|\Omega\|_2$ in (8) gives
$$
  \boxed{\quad
  (M_3-2\sqrt{M_2}-6\sqrt{M_4})\,d(g,Vg)
        \le [(M_2+1)/2+2\sqrt{M_2}]\,\eta.
        \quad}
 \tag{12}
$$
For example, for $h'\le1/4096$ and $Nh'\ge1$, this gives $d(g,Vg)\le14\eta$. Indeed
$$
     h'M_3\ge\int_0^1(2+x)^{-3}dx=5/72,\quad
     h'M_2\le 5h'/4+1/2\le9/16,\quad
     h'M_4\le17h'/16+1/24\le1/16 .
$$
After multiplying (12) by $h'$ the left coefficient is at least $5/72-3/64$, and the right at most $9/32+1/8192+3/128$.

## 6. What was used

The ingredients include the discrete Hardy inequality, scalar convex duality and eigenvalue estimates. The contribution proposed here is the specific reconstruction objective, its dimension-independent control in (2), and the directly checkable residual in (11). The factor $1/2$ in (7) explains why the leading coefficient in (3) matches [the continuum upper bound](OPERATOR.md#2-identifying-the-ground-with-a-linear-error-bound). The finite proof cannot simply invoke compactness since every operator at finite $N$ is compact.

This is different input data from [Qi and Ranard's reconstruction from a single eigenstate](https://arxiv.org/abs/1712.01850) [C327-19] and [Yu, Shi, Chiribella and Zhao's robustness of determination by local marginals](https://arxiv.org/abs/2604.05508) [C328-1]. We start from a noisy **measurement** on two copies. The model promises a family of ideal measurements. No Hamiltonian locality, measured ground samples or uniqueness premise for a state from its reduced density matrices is used. Operator norm access to an entire effect can still require substantial experimental resources. The proof does not estimate that sample cost.

