# The exact set of next answers

A device has been calibrated up to a given order. How well does that constrain the next bit at a chosen time? Can several proposed forecasts all come from **one** clock? These are different questions. An unconstrained hidden frequency can mimic any phase at a single nonzero lag on the line. At two or more lags its phases have to be consistent.

Here are three results for the specified calibration below.

1. The exact interval for one extended record is given by two quadratic minimizations on a ball. An energy cutoff cuts the ball by one plane. This gives both endpoint models.
2. Simultaneous forecasts on a finite time grid have an exact semidefinite description, including with a prescribed positive energy band. There is a finite size bound in terms of the calibration and the grid, independent of the competing dimension.
3. With a bounded band, the ambiguity of near-immediate repetition has an exact **quadratic** coefficient. It is strictly positive as soon as the prefix enters an uncalibrated direction and the band has positive width.

These are candidate results combining familiar tools. The [prediction criterion](PREDICTION.md) asks when **all** future records are already determined from classical data. The [single-record bound](STRING.md) gives a uniform worst case across calibrations.

## 1. Calibration and the part of a projection that remains unknown

Use translated projections $P_t=U_t P U_t^*$ with $U_t=e^{-itH}$, nonnegative energy, unit input $g$ and unique ground $Hg=0$. The inner product is linear in its second slot. For $n\ge1$ suppose we know consistent ordered expectations of all products through $2n-1$, at all real labels. Real parts suffice by [one-sided recovery](STRING.md#4-why-2n2-dimensions-are-necessary-at-equality). Take the closed span $V$ of the words through length $n-1$ on $g$. The Gram entries use at most $2n-2$ letters. The translations on $V$ are determined by shifting the words. One more letter gives the compression to $V$ of the seed,
$$
       A=\Pi_V P|_V,\qquad 0\le A\le I.
$$
Conversely, this space, input, translation and compression suffice for the calibration. Through length $n-2$ the seed takes vectors back to $V$. This is forced if one has any realization since these vectors' norms after the test are fixed by $A$. Split longer expectations around their middle letter. No unknown matrix entry is needed through $2n-1$.

One may start with **any** such calibrated compression, including one admitted by the [classical pair data](PAIRS.md) for $n=2$. If those data allow several compressions one must take the union over them. The optimization below holds with the compression fixed. Unrestricted extra levels are allowed, with the energy restriction on the orthogonal complement of $V$ stated in each case.

Put
$$
 B=(A-A^2)^{1/2},\qquad D=\overline{\operatorname{ran}B},\qquad A_D=A|_D .
$$
If $D=0$, all questions stay in $V$ and all answers are fixed. In general, up to coordinates on $V^\perp$, **every** realizing seed is
$$
 P=\begin{pmatrix}A&B&0\\ B&I_D-A_D&0\\0&0&Q\end{pmatrix}
           \quad\text{on } V\oplus D\oplus N,                     \tag{1}
$$
where $B$ is restricted or corestricted in the off-diagonal slots and $Q$ is any projection. Indeed the hidden part $K$ of $P|_V$ has $K^*K=A-A^2$. The correspondence $Bv\mapsto Kv$ is an isometry on the range. In those coordinates $P^2=P$ fixes the hidden diagonal on the dense range of $B$ and gives zero coupling from it to $N$. Conversely (1) squares to itself, preserves all shorter actions and realizes the ordered data. The dynamics on $D\oplus N$ are free subject to the spectral condition. In particular **$D$ need not be invariant**. This is standard geometry of two subspaces, see [Halmos](https://doi.org/10.2307/1995288).

Express a length-$n$ prefix in the coordinates of its last question at date $s$. The preceding vector in those coordinates is a known $v\in V$. For a final yes set $(x,y)=(Av,Bv)$, for no set $(x,y)=((I-A)v,-Bv)$. The prefix probability is $p=\|x\|^2+\|y\|^2$. Write $r=\|y\|$, $J:D\hookrightarrow V^\perp$ for the inclusion and $H_h$ for the hidden generator. Before the next question at lag $\tau$ the vector in its coordinates is
$$
         X=e^{i\tau H|_V}x,\qquad Y=e^{i\tau H_h}Jy=Jz+u,
              \quad u\in N,\quad \|u\|^2=r^2-\|z\|^2 .
$$
Equation (1) gives the two joint probabilities
$$
 \begin{aligned}
  p_+ &= \|\sqrt A\,X+\sqrt{I-A}\,z\|^2 + \|Qu\|^2,\\
  p_- &= \|\sqrt{I-A}\,X-\sqrt A\,z\|^2 + \|(I-Q)u\|^2 .
 \end{aligned}                                                    \tag{2}
$$
Dividing by $p>0$ gives the conditional version.

## 2. Exactly one lag

For a specified nonzero lag on the line and unrestricted positive hidden energies let $\mathcal B=\{z\in D:\|z\|\le r\}$. If instead hidden energies must lie in $[\Omega-b,\Omega+b]\subset(0,\infty)$, intersect that ball with
$$
     \operatorname{Re}\langle e^{i\Omega\tau}y,z\rangle
         \ \ge\ r^2\cos\bigl(\min(\pi,b|\tau|)\bigr).             \tag{3}
$$
At zero lag use $z=y$ in all cases. The exact interval for $p_+$ is
$$
 \boxed{
 \left[
 \min_{z\in\mathcal B}\|\sqrt A\,X+\sqrt{I-A}\,z\|^2,\quad
 p-\min_{z\in\mathcal B}\|\sqrt{I-A}\,X-\sqrt A\,z\|^2
 \right].}                                                       \tag{4}
$$
In (4) $\mathcal B$ includes the cut (3) when imposed. For example a band of width $2b$ already admits the entire unrestricted interval at $b|\tau|\ge\pi$. Uncertainty cannot be removed by sampling one long lag with a known energy cutoff.

**Proof.** The spectral theorem gives (3) and orthogonal projection gives the ball. For the converse take any point in the cut ball. Choose $u$ of the remaining norm. For $r>0$, set $e=Jy/r$, $f=e^{-i\Omega\tau}(Jz+u)/r$. In a plane with first unit vector $e$ write $f=a e+d e_2$, $d\ge0$. The unitary
$$
                  \begin{pmatrix} a&-d\\ d&\bar a\end{pmatrix}
$$
takes $e$ to $f$ with eigenvalues $e^{\pm i\theta}$, $\cos\theta=\operatorname{Re}a$. Add a spare direction if needed. By (3), $\theta\le b|\tau|$. The centered frequencies $\pm\theta/\tau$ in that plane and zero elsewhere, shifted by $\Omega$, realize $Y$. In the unbounded case choose a positive frequency for each required phase, adding full turns. The zero-vector case is immediate. For a given $z$ the entire contribution from zero to $\|u\|^2$ is possible by varying $Q$, adding one spare direction if necessary. The minima exist by weak compactness and lower semicontinuity. Continuity on the connected product of the cut ball with $[0,1]$ fills the interval. This proves (4).

**A one-variable version without a cutoff.** In the lower endpoint keep the part of $X$ in $\ker(I-A)$ automatically. Functional calculus gives
$$
 \min_{\|z\|\le r}\|\sqrt A X+\sqrt{I-A}\,z\|^2
  =\sup_{\lambda>0}\lambda\left(
        \left\langle X,A((1+\lambda)I-A)^{-1}X\right\rangle-r^2\right).
                                                                    \tag{5}
$$
Complete the square after adding $\lambda(\|z\|^2-r^2)$. The unconstrained minimizer is $-((1+\lambda)I-A)^{-1}BX\in D$. Its norm decreases continuously to zero. If it reaches $r$, equality follows. If it stays below $r$ let $\lambda\downarrow0$ and bound the penalty by $\lambda r^2$. If $r=0$ take $\lambda\to\infty$. Exchange $A,I-A$ for the upper endpoint's subtracted minimum. This is the quadratic optimization of a norm over a ball.

For orientation, at $n=1$ we have $A=p_0$ on the ground, where $p_0$ is the single yes probability. After yes, the uncut range is $[p_0(2p_0-1)_+^2,p_0]$, exactly the exception in [STRING](STRING.md). Generally, taking $z=0$ in (2) already gives width at least $r^2$ for the uncut interval. Interference can make it larger. [RETURN §3](RETURN.md#3-how-much-predictive-ambiguity-survives-every-delay) proves the best uniform guarantee when the hidden evolution is shared and gives a sharp example for the full interval at one lag.


## 3. Many forecasts, one device

Let $\tau_1,\ldots,\tau_s$ denote requested lags. The same lag may serve any number of different histories. Take the operator-valued Fourier transform
$$
 L(t)=J^*e^{itH_h}J,\quad L(0)=I_D,\quad
 Z=[L(\tau_1)\ \cdots\ L(\tau_s)],\qquad
 G_{ij}=L(\tau_j-\tau_i).
$$
Define $W$ on $D^s$ by the following **two** inequalities,
$$
 W\succeq Z^*(I_D-A_D)Z,\qquad
 G-W\succeq Z^*A_D Z.                                             \tag{6}
$$
These are linear matrix inequalities by the Schur complement. For instance the first requires a positive block matrix with diagonal $W,I_D$ and lower-left block $\sqrt{I_D-A_D}\,Z$. The proposed yes probabilities at lag $\tau_j$ must obey
$$
   p_+(x,y,j)=\langle X,AX\rangle+
     2\operatorname{Re}\langle BX,L(\tau_j)y\rangle+
                       \langle y,W_{jj}y\rangle.                  \tag{7}
$$
Use $X$ for that lag and history. All quantities on the right are affine in the unknown blocks. A no probability is the remainder. Projecting these constraints and the spectral condition on $L$ onto the list of probabilities gives **exactly** the jointly possible forecasts.

**Proof.** Write $Y_j=e^{i\tau_j H_h}J$ as a map on $D$, and concatenate $Y=[Y_1\ \cdots\ Y_s]=JZ+U$. Then $Y^*Y=G$, $U^*U=G-Z^*Z$, and in a realization
$$
                       W=Z^*(I_D-A_D)Z+U^*QU.
$$
This proves necessity. Conversely the positive form $C=W-Z^*(I_D-A_D)Z$ satisfies $0\le C\le U^*U$. Hence $\langle v,Cw\rangle$ defines a bounded positive contraction on the closed span of $Uv,Uw$ by using them as arguments. Cauchy–Schwarz for positive forms proves well-definedness and continuity. Dilate that contraction to a projection $Q$ as in (1), adding one copy of the residual span with any allowed positive energy. This leaves $Y$ and the visible calibration unchanged. It gives (7) simultaneously, including when several predictions refer to nonorthogonal $y$.

**Spectral condition in general.** $L$ must be the Fourier transform with sign $+itE$ of a positive operator-valued measure of total mass $I_D$ on the allowed positive energies. Sufficiency follows by representing simple $D$-valued functions with their inner product integrated against the measure, factoring out zero norm, and completing. Embed $D$ by constant functions and multiply by $e^{itE}$. This is the usual dilation argument. In finite $D$ at finitely many lags only finite support is needed. To see this, dominate the measure by its scalar trace measure. Its density is positive with trace one almost everywhere. The integrals, including total mass, are a finite-dimensional barycenter of the corresponding vectors of weighted phases. Such a barycenter belongs to the convex hull even on a nonclosed range. In the relative interior this follows from the equality of relative interiors with the closure. On a supporting face the distribution lies on the face almost surely, so use induction on dimension. Carathéodory gives a finite combination. This is an existence statement. Incommensurate unbounded frequencies can still produce a nonclosed set.

On a clock of period $T$ use positive integer multiples of $2\pi/T$. For rational multiples of a period with common denominator $q$, the exact condition is one positive operator per residue modulo $q$, summing to $I_D$. Residue zero can use harmonic $q$. These give the $L$ blocks by a discrete Fourier sum. At a single irrational fraction the phases are dense, so the **closure** of the range is the uncut interval (4). Indeed the finite-dimensional rotation on one plane in section 2 can be approximated by available eigenphases, with any additional orthogonal directions assigned nearby phases. Equality at the extreme need not be possible. At a first yes of probability strictly between zero and one the upper endpoint would require the hidden vector to return exactly in phase, impossible at an irrational fraction with no zero-energy hidden state.

## 4. Exact finite program on a grid, including a band

Suppose the requested lags belong to $\delta\mathbb Z$ on the line, $\delta>0$. Include zero among them when computing the integer range $M=(\max\tau-\min\tau)/\delta$. Introduce variables $L_j=L(j\delta)$, $|j|\le M$, with $L_{-j}=L_j^*$ and $L_0=I_D$. Require the Toeplitz constraint
$$
                        [L_{j-i}]_{0\le i,j\le M}\succeq0.        \tag{8}
$$
This suffices for unrestricted positive hidden energies. If a hidden band $[\Omega-b,\Omega+b]\subset(0,\infty)$ has $b\delta\ge\pi$, the same condition suffices. Otherwise set $K_j=e^{-ij\delta\Omega}L_j$ and $\alpha=b\delta<\pi$, and require in addition
$$
 \left[\frac{K_{j-i+1}+K_{j-i-1}}2-\cos\alpha\,K_{j-i}
                    \right]_{0\le i,j<M}\succeq0.                 \tag{9}
$$
In finite visible dimension, (6)–(9) are an exact semidefinite program for optimizing any linear combination of forecasts. No moments beyond the grid diameter are needed. Every feasible forecast is realized using total dimension at most
$$
                      \dim V + (2M+1)\dim D .                     \tag{10}
$$

**Proof for the full circle of phases.** Realize (8) by Gram isometries $V_j:D\to\mathcal L$ spanning a space of dimension at most $(M+1)\dim D$. Mapping $V_j$ to $V_{j+1}$ for $j<M$ is isometric on their span by the Toeplitz identity. In finite dimension it extends to a unitary on that space. A logarithm with strictly positive energies realizes its phases. In infinite dimension one can add a sufficiently large unused summand to match the two orthogonal complements before extending. In either case $V_0$ is the required embedding. With a band covering the circle choose a logarithm inside the band. The residual $U$ used for (6) lies orthogonal to $V_0D$, even at negative lags, so in finite dimension its projection dilation requires at most $M\dim D$ more dimensions. This proves (10).

**Proof for an arc.** Take Gram isometries $V_j$ for the centered moments $K_j$. Condition (9) is necessary by integrating the nonnegative function $\cos(\delta(E-\Omega))-\cos\alpha$ against squared amplitudes. Define maps
$$
             C_j=(V_{j+1}+V_j)/2,\qquad D_j=(V_{j+1}-V_j)/(2i).
$$
The map $T:C_j v\mapsto D_jv$ is symmetric on the span by $V_{j+1}^*V_{\ell+1}=V_j^*V_\ell$. Equation (9) is exactly
$$
     \left\|\sum D_jv_j\right\|^2\le
              \tan^2(\alpha/2)\left\|\sum C_jv_j\right\|^2,
$$
so $T$ is well defined and bounded there. When $\alpha=0$ the steps are identical. Otherwise extend $T$ to a self-adjoint operator of the same bound. Here is a direct justification. Divide by that bound and write the partial operator on its closed domain as the column $(R,S)^\top$ with $R=R^*$ the compression. Since $S^*S\le I-R^2$, factor $S=F\sqrt{I-R^2}$ for a contraction $F$ by the same range argument used in section 3. The self-adjoint unitary with blocks $R,\sqrt{I-R^2},\sqrt{I-R^2},-R$ becomes a self-adjoint contraction after multiplying on the left by $\operatorname{diag}(I,F)$ and on the right by its adjoint. This extends the column. Rescale.

Now $(I+iT)(I-iT)^{-1}$ sends $V_j$ to $V_{j+1}$ since $(I-iT)C_j=V_j$ and $(I+iT)C_j=V_{j+1}$. Its phases belong to $[-\alpha,\alpha]$. Restore the common center. This proves sufficiency without increasing the Gram dimension. If $M=0$ there is no shift to prescribe.

**A test that catches incompatible predictions.** Starting with a single yes probability $1/2$, suppose a second yes at lag $\delta$ has joint probability $1/2$. Equation (2) forces $e^{i\delta H_h}Jy=Jy$. Thus at $2\delta$ the joint probability is again $1/2$. The separate allowed interval at $2\delta$ was $[0,1/2]$. The grid program enforces this relation even when no frequency model is supplied in advance.

The time-grid moment problem has a substantial prior literature. See [Zagorodnyuk on matrix moments](https://arxiv.org/abs/1012.1534) and [operator moments](https://arxiv.org/abs/1501.02396), and [Yang and Xie on frequency-selective decomposition](https://arxiv.org/abs/1605.02431). We include the proof to make clear which degree is sufficient and how it couples to the unknown **projective readout**. The new prediction claim concerns the simultaneous constraints (6)–(7) and their attainability under the original calibration.


## 5. What can be learned from near-immediate repeats?

Assume the visible generator $H_V$ is bounded here, and the hidden band is $[\Omega-b,\Omega+b]\subset(0,\infty)$. In a prefix ending in yes, an immediate no is impossible. Its joint probability at small lag obeys
$$
              p_-(\tau)=\tau^2 \gamma_-+O(|\tau|^3).
$$
This expansion is uniform over the allowed devices. With $a=\sqrt{I-A}(H_V-\Omega I)x$ the exact interval of coefficients is
$$
\begin{aligned}
 \min\gamma_- &= \min_{k\in\mathcal K}\|a-\sqrt A k\|^2,\\
 \max\gamma_- &= b^2r^2+\max_{k\in\mathcal K}
                          \big(\|a-\sqrt A k\|^2-\|k\|^2\big),\\
 \mathcal K &=\{k\in D:\|k\|\le br,\ \operatorname{Im}\langle y,k\rangle=0\}.
\end{aligned}                                                       \tag{11}
$$
Both extrema exist by weak compactness, using the negative quadratic $-\langle k,(I-A)k\rangle$ in the maximum. The difference is at least $b^2r^2$ by taking $k=0$ in both expressions. With $b>0$ the width vanishes **exactly** when the prefix does not enter the hidden space. For a prefix ending in no, use $a=\sqrt A (H_V-\Omega I)x$ and replace $-\sqrt A k$ by $+\sqrt{I-A} k$.

To see this, write $T=H_h-\Omega I$. Subtract the same scalar from both generators since a common phase has no effect. In the coordinates of (1), $TJ y=Jk+u$ with $k\in\mathcal K$ and $\|u\|^2\le b^2r^2-\|k\|^2$. All such choices are possible. For $r>0$ the first column of the desired operator in the plane of $Jy,TJy$, divided by $r$ for the unit input, has real first entry $c$ and nonnegative second entry $d$ in a suitable basis. The matrix with diagonal $c,-c$ and off-diagonal $d$ extends it self-adjointly with norm $\sqrt{c^2+d^2}\le b$. Zero may be used elsewhere. The case $r=0$ requires zero image only. Since the opposite projection kills the incoming vector, its leading amplitude is that projection applied to $i\tau$ times the centered generator. The norm remainder before squaring is at most $\tau^2\max(\|H_V-\Omega I\|,b)^2\sqrt p/2$ by the scalar exponential remainder. Equation (2) gives the displayed coefficient with extra term $\|(I-Q)u\|^2$. Varying $u,Q$ proves (11), including intermediate values. Uniformity implies that (11) is also the leading expansion of the endpoints of the prediction interval itself.

**Joint coefficient test.** For many prefixes introduce a single self-adjoint $K$ on $D$ and positive operators $W_-,W_+$ there. Require
$$
    W_-\succeq K A_D K,\qquad W_+\succeq K(I_D-A_D)K,\qquad
                     W_-+W_+\preceq b^2 I_D.                       \tag{12}
$$
With $a$ defined for the appropriate sign as above, the complete set of coefficients comes from the affine equations
$$
\begin{aligned}
 \gamma_-&=\|a\|^2-2\operatorname{Re}\langle a,\sqrt A K y\rangle
                  +\langle y,W_-y\rangle &&\text{after yes},\\
 \gamma_+&=\|a\|^2+2\operatorname{Re}\langle a,\sqrt{I-A}K y\rangle
                  +\langle y,W_+y\rangle &&\text{after no}.
\end{aligned}
$$
Indeed set $K=J^*T J$ and split the residual of $TJ$ by the complementary projections $I-Q,Q$. Their Gram operators give the two slacks in (12). Conversely take square roots of those slacks in orthogonal auxiliary copies, assign $Q=0,1$ respectively, and extend the resulting symmetric column by the contraction argument in section 4. This realizes all coefficients in one clock. In finite dimension minimizing $b^2$ in (12), for fixed center and fixed calibration, gives the least hidden squared half-width required by those observations whenever a solution with $b<\Omega$ exists.

The quadratic onset itself is the familiar mechanism of the [quantum Zeno effect](https://arxiv.org/abs/quant-ph/0004040). The extra statements are about *how much that coefficient can change between completions* and how the changes are constrained together. They concern the leading short-lag probability of one opposite outcome. No physical assertion about arbitrarily rapid repeated interventions is assumed.

## 6. Checks and limits

The [finite checks](verification/next.py) construct operator examples and compare the formulas to the original measurements. [Pair checks](verification/pairs.py) cover a source of the initial compressions. Independent access to the frequencies outside $V$, the rank of $P$, a promised dimension or locality can narrow the intervals. Only a positive band on the unused spectrum is included explicitly here. A complete table of ordered expectations and infinitely precise derivatives are idealizations.

