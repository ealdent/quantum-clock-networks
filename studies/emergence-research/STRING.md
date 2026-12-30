# How accurately can one predict a specified record?

Suppose two models agree on the real parts of **all ordered products of at most $2n-1$ questions**. A question is an orthogonal projection. What can still change in the joint probability of a particular sequence of $n+1$ binary answers? Tests act by the corresponding projection, with the complement for a no. No renormalization is made along the selected branch.

For $n\ge2$ the largest possible change is
$$
         D_n=4^{-n}\sqrt{2n+1}\left(1+\frac1{2n}\right)^n.       \tag{1}
$$
This holds even restricting the extremizers to two copies of **one continuous time evolution**, with a common Hamiltonian, the same simple ground preparation and two equal-rank seed projections. The models agree on the full complex products through that order. For unique-ground clocks the least dimension of either member of an attaining pair is $2n+2$. All directions can be reached.

The first case is different. $D_1=3\sqrt3/8$ if independent labels are allowed. For one orbit in each model the sharp value drops to $16/27$. These are candidate results. The bound (1) is a worst case over experiments and records, including the signs of the answers. The upper bound applies to each fixed string even under adaptive choice of the next label.

| First $n$ answers | Maximum change for this one extended record | Maximum total variation of all extended records | Maximum for one record if given one additional order |
|---|---:|---:|---:|
| 2 | 0.218366 | 0.707107 | 0.0625 |
| 3 | 0.065646 | 0.433013 | 0.015625 |
| 4 | 0.018771 | 0.250000 | 0.00390625 |

The last two columns follow from [HORIZON](HORIZON.md) and [BOUNDARY](BOUNDARY.md). One more order reduces the worst ambiguity for a single event by a factor asymptotic to $\sqrt{2en}$. The input products are amplitudes. If the probabilities of all strings through length $2n-1$ were provided instead, the answer at $n+1\le2n-1$ would already be there.

## 1. A predictor using only shorter words

Work over the underlying real Hilbert space with inner product the real part. Each selected answer acts by $(I+R_j)/2$, where $R_j$ is a symmetric involution. Use a unit vector $g$ for the input. Write $w$ for the unnormalized state after the prefix, and $F$ for the last selected reflection at step $n+1$. Thus the desired probability is $(\|w\|^2+\langle w,Fw\rangle)/2$.

Take any $k>0$, write $c=1/k$, $W=1+k$. Start $w=u=v=g$. At each prefix step update simultaneously, with $R$ the signed reflection for that step,
$$
     w'=\frac{w+Rw}2,\qquad u'=\frac{v+Ru}2,\qquad
     v'=\frac{Rv-cu}2.                                          \tag{2}
$$
Form the estimate
$$
 E=\tfrac12\left[\|w\|^2+\langle w-u,F(w+u)\rangle+
             \frac{k}{W}\langle u-v,F(u-v)\rangle\right].          \tag{3}
$$
After $j$ steps $w-u$ has degree at most $j-2$, and $w-v$ at most $j-1$. A negative degree signifies zero. This follows at once by subtracting in (2). The highest degrees in both inner products in (3) are therefore at most $2n-1$. The norm term also has this degree by collapsing the two consecutive copies of the last prefix projection. All coefficients are specified by the experiment. One may compute (3) by symbolic expansion without access to any of the unobserved vectors.

Here is the key identity. The cross terms on the left cancel by self-adjointness.
$$
  \|u'\|^2+k\|v'\|^2=\frac{1+c}{4}(\|u\|^2+k\|v\|^2).
$$
The actual probability minus $E$ is
$$
       \frac{\langle u,F(u+kv)\rangle+k\langle v,F(u-v)\rangle}{2W}.
$$
Since $\|u+kv\|^2+k\|u-v\|^2=W(\|u\|^2+k\|v\|^2)$, Cauchy–Schwarz bounds its magnitude by
$$
                 \tfrac12 \sqrt{1+k}\left(\frac{1+1/k}{4}\right)^n.
$$
The minimum occurs at $k=2n$ by differentiating the logarithm. Apply to both devices for (1). The attaining pair below proves that **no rule using just these data**, linear or nonlinear, can improve this worst absolute error $D_n/2$. This resolves a uniform prediction problem. The tight interval for specific data can be smaller, see [NEXT](NEXT.md).

This proof requires neither stationarity nor a finite dimension. Substantively, it replaces a polynomial of degree $2n+1$ in noncommuting projections by one of degree $2n-1$ with a sharp uniform error. For comparison, [Budroni et al.](https://arxiv.org/pdf/1302.6223#page=7) optimize temporal correlations by completing a moment matrix. Here the shorter products directly evaluate (3), and there is a single-orbit example matching the approximation error. This comparison does not certify priority.

## 2. Construction for $n\ge 2$

Use $k=2n$, $c=1/k$, $h=1+c$, $f=\sqrt{1-c^2}$ and signs $\sigma_j=(-1)^{j-1}$. Use orthonormal coordinates in consecutive subspaces (grades),
$$
    g=b_0,\qquad (a_i,b_i)_{1\le i\le n-2},\qquad
    (a_{n-1},b_{n-1},z),\qquad(a_n,b_n).
$$
Two seed reflections have the same matrix on each disjoint pair $(b_{j-1},a_j)$,
$$
         \sigma_j\begin{pmatrix}c&f\\ f&-c\end{pmatrix}.
$$
On $(z,b_n)$ one swaps the two and the other swaps with a minus sign. Take the yes projections to be half identity plus half the reflection. Each has rank $n+1$.

The Hamiltonian preserves every grade. Consequently a test moves by at most one grade and every difference has an endpoint on grade $n$ and the other on grade $n-1$. Reaching one endpoint from $g$, crossing, and returning to $g$ requires at least $2n$ operations. Telescoping the product difference proves even complex agreement through $2n-1$ at **all** real labels. In fact the two prefix vectors coincide through $n-1$ steps, and in the chosen run they coincide through $n$.

Take $U_t=e^{-itH}$ and projections $U_t P U_t^*$. The first test is at zero. In coordinates moving with the tests one applies $e^{iH\Delta_j}$ from test $j$ to the next, with gaps $\Delta_j>0$. Select answers with signs $\sigma_j$ for the first $n$ tests. Temporarily multiply the vector by two per prefix step. Immediately after step $i$, the norms on grades $i$ and $i-1$ will be
$$
              T_i^2=h^i(1-ic),\qquad S_i^2=i h^{i+1}.             \tag{4}
$$
The first step gives $h g+f a_1$, as required. Before step $i+1$ arrange the corresponding components to be, up to the same phase,
$$
 T_i(\alpha_i a_i+\beta_i b_i),\quad S_i b_{i-1},\qquad
 \alpha_i=-\frac{cS_i}{fT_i},\qquad \beta_i=\sqrt{1-\alpha_i^2}.
$$
These are valid since $f^2T_i^2-c^2S_i^2=h^{i+1}(1-(i+1)c)>0$. The alternating answer sign makes the new grade-$i$ component
$$
                h\left(-\frac{S_i}{f}a_i+\beta_i T_i b_i\right)
                    = S_{i+1} v_i
$$
and the new top component $f\beta_i T_i a_{i+1}=T_{i+1} a_{i+1}$. This proves (4) recursively. At the last gap take $v_{n-1}$ to $z$ and $a_n$ to $b_n$. A final yes then differs by
$$
                  \frac{2S_nT_n}{4^n}=D_n.
$$
Only the sign of the swap contributes. Components below the last two grades cancel.

## 3. A common time-independent Hamiltonian does all the rotations

Take $\Delta_1=1$. On grade $i<n-1$ the motion needed at gap $\Delta_i$ sends $a_i$ to $w_i=\alpha_i a_i+\beta_i b_i$. The next gap must send $v_i$ to $b_i$. Choose a positive representative for the first rotation angle and divide by the already chosen $\Delta_i$ to fix the angular velocity. Choose a positive representative for the second angle and divide by that same velocity to fix $\Delta_{i+1}$. The lower grades have completed their part by then.

On grade $n-1$ the target of the second rotation is $z$. The two requirements are compatible with rotation about the **same axis**. Choose a unit vector orthogonal both to $a_i-w_i$ and to $v_i-z$. Each source and target have equal axial component, so a rotation around this axis takes one to the other. Choose its speed and the next gap as before. On the last grade simply turn $a_n$ to $b_n$ at $\Delta_n$.

A real rotation group has a skew generator $L$. Set $H=-iL+\Omega I$ on all positive grades, $Hg=0$, where $\Omega$ is a multiple of $2\pi$ larger than all angular speeds. This gives a simple ground. The first gap has unit common phase, as needed for interference with $g$. All later interfering components have positive grade and acquire the same phase. The common shift therefore preserves the calculation. Every grade is spanned successively from the preceding one and translations. For the three-dimensional grade the first two translates span $a_i,b_i$, and the translate of $v_i$ adds $z$. This verifies reachability too.


## 4. Why $2n+2$ dimensions are necessary at equality

Here one seed per model and stationarity of the preparation matter. Use the spaces $V_j$ spanned by words through length $j$ and their successive orthogonal increments $L_j$, as in [BOUNDARY `5](BOUNDARY.md#5-how-many-levels-could-hide-a-difference). Use **complex** spans for the dimension claim. We first prove it under agreement of complex moments, then show why agreement of real parts suffices for unique-ground clocks.

**Equality forces the shortest residuals.** First suppose complex moments agree. For $1\le j\le n$, the cost $\|u_j\|^2+k\|v_j\|^2$ must already be minimal among all choices that keep $w_j-u_j$ in $V_{j-2}$ and $w_j-v_j$ in $V_{j-1}$ (negative spaces are zero). Otherwise subtract a common polynomial of the indicated lower degree from one residual to decrease the cost strictly. The improvement is the same on both sides because its cross term has length at most $2j-1$. Propagate by (2). The center (3) remains the same **between** the devices and both errors would be smaller. In infinite dimension one improving finite combination suffices. It follows that
$$
    v_j=\Pi_{L_j}w_j,\qquad u_j-v_j=\Pi_{L_{j-1}}w_j.               \tag{5}
$$
Here $\Pi$ denotes orthogonal projection. The argument also holds for real spans given only real moments. For a positive-energy model one can instead use the fact that the complex products through the specified length are determined by the real parts, as proved just below.

At equality in the last Cauchy–Schwarz step, for some $\epsilon=\pm1$,
$$
       F(u_n+kv_n)=\epsilon\sqrt W\,u_n,\qquad
       F(u_n-v_n)=\epsilon\sqrt W\,v_n .
$$
Thus $v_n$ is nonzero since otherwise both residuals would vanish. The map from $L_{n-1}$ up to $L_n$ in the last reflection has singular value one. It takes $u_n-v_n$ entirely into the top space. Every such upward map for a signed test has the same singular values since time shifts preserve grades.

In the **preceding** test let $X=v_{n-1}$, let $B$ be its upward block from $L_{n-1}$ to $L_n$, and let $C$ be its diagonal block on $L_{n-1}$. By (2) and (5),
$$
                         BX=2v_n\ne0,\qquad CX=cX.
$$
If $B$ had rank one, its single nonzero singular value would be one. Its input singular vector would have to lie in $\ker C$ by isometry. Because $C$ is self-adjoint and $c\ne0$, $X$ would be orthogonal to this vector, a contradiction. Hence the upward block has rank at least two. For a single seed the incoming block into $L_{n-1}$ is nonzero and is killed by this outgoing block, by squaring the reflection at that same setting. Consequently $\dim L_{n-1}\ge3$, $\dim L_n\ge2$, and the earlier intermediate grades have dimension at least two by the same incoming-kernel argument. Including $g$ gives $2n+2$.

**Real parts at all dates.** For clarity, the positive-energy conversion here requires a unique ground. Recover the complex words inductively. In a word split into two nonempty factors $L,R$, translate the right-hand factor as a whole by $s$. Its expectation has the form $\langle L^*g,U_s Rg\rangle$ with spectral measure supported on nonnegative energies. The real part fixes the strictly positive portion by one-sided Fourier uniqueness, including complex phases. The zero atom is the product of the two shorter expectations. This also proves the claim with any finite number of letters, starting from a real one-letter expectation. Hence for unique-ground clocks we get the complex dimension assertion even if only the real moments agree. For a general stationary preparation the complex-moment version suffices.

## 5. Two answers

Allow arbitrary labels first. In a real plane take first reflection with first column $(1/2,\sqrt3/2)$ and diagonal entries of opposite sign, with $g=(1,0)$. Take the second to exchange the two axes with opposite signs in the two models. Their single-letter data agree and the gap is $D_1$.

For one orbit let the first desired answer have probability $p$. Treat the second desired answer as the same sign, since complementing just that answer preserves the absolute gap. Put $v=P_i g$, $w=P_j g$, both of norm $\sqrt p$. The centered parts $v-pg,w-pg$ have squared norm $p(1-p)$, so $\operatorname{Re}\langle v,w\rangle\ge p(2p-1)$. As $w$ lies in the second yes space this bounds the joint probability between $p(2p-1)_+^2$ and $p$. The interval has width at most $1/2$ below $p=1/2$, and above that its width is $4p^2(1-p)$, with maximum $16/27$ at $p=2/3$. Take $g=e_0$ and project onto $(\sqrt{2/3},\sqrt{1/3})$. The two excitation energies $1$ and $2$ give the endpoints at lag $\pi$.

## 6. Verification

* [OneCost](ModularTime/OneCost.lean) proves the recurrence and the error estimate. [OneOrder](ModularTime/OneOrder.lean) tracks the cancellations, including the zero terms of negative formal degree.
* [SingleRecord](ModularTime/SingleRecord.lean) proves `center_eq`, `predict` and `sharp` for the actual outcome probabilities. Lists in the recurrence are reversed, so `sharp` takes the physical order explicitly. [TwoAnswers](ModularTime/TwoAnswers.lean) proves the $16/27$ upper bound for the same chosen answer at both times.
* [Independent check](verification/string_bound.py) constructs the two Hermitian matrices, diagonalizes the Hamiltonian and computes both the rotating-frame populations and the joint probabilities at absolute dates for $2\le n\le14$. It checks 390 additional schedules away from the designed dates and the qubit example. Attainment, minimality and the spectral argument are analytic proofs.

