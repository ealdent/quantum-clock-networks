# The clock order leaves a signature in the wiring

[Study 26](README.md) · [Stationary equations](Resonance.md) · [Matrix checks](checks/wiring.py)

In the ordered case, every two visible sites must couple in the effective constraint. Yet the very same zero equations can be implemented by a path with no direct visible-to-visible links. **Exactly $N-1$ extra scalar modes suffice and are necessary** in the mediation problem below. This changes what can be inferred from the physical locality of a proposed universe.

Use the coordinates of [the reconstruction](Resonance.md), $N$ visible sites **including** the reference, $c=ib\ne0$ and real $d_i$. Index them in the inferred circular order. In this section $W=-H_*$, $w=WX$ and the two faces at $i$ are

$$
Y_i^\pm=X_i+(d_i\pm c)w_i,\qquad Y_i^+=Y_{\mathrm{next}(i)}^- . \tag{1}
$$

Crucially (1) holds for **every** $X$ when its load is $WX$, whether or not $w$ is a particular diagonal detuning. Conversely, given $X$, the only loads solving the links are $WX$. [Circle.lean](formal/Circle.lean) includes the reference row and [Successor.lean](formal/Successor.lean) constructs a single cyclic successor. There is no missing edge at the cut.

## 1. A one-dimensional restriction on all principal submatrices

At any position allow either $X_i=0$ with arbitrary $w_i$, or $w_i=t_iX_i$ for real $t_i$. In either case if $Y_i^-=0$, then $X_i=w_i=0$. The factors $d_i-c$ and $1+(d_i-c)t_i$ cannot vanish. Now the outgoing face vanishes as well. Propagate this zero around the loop.

Thus on **any linear subspace** obeying these local restrictions, one incoming complex number is injective and the dimension is at most one. The condition need not hold on superpositions taken outside the subspace. [Capacity.lean](formal/Capacity.lean) proves this statement, including the branch $X_i=0$.

Apply the argument to a principal submatrix of $H_*$ plus an arbitrary real diagonal perturbation. For any real eigenvalue put its eigenvector on the retained sites and zero elsewhere. The retained rows give real diagonal loads. The omitted rows are allowed by the first alternative. Consequently **all eigenvalues are simple**. Each eigenvector has full support on the retained sites since a zero there would also give zero load. Real diagonal changes and the diagonal congruence back to physical coordinates preserve this conclusion by absorbing real weights into the loads.

In particular, two uncoupled visible sites would give a diagonal two-site principal block whose diagonal could be canceled. Its two-dimensional kernel is impossible. [Wiring.lean](formal/Wiring.lean) checks the two-column contradiction and the dimension reduction. Locality in the original basis is therefore a genuine restriction if every mode has been counted.

## 2. Reconstruct the neighbors without a handed probe

Split the visible circle into nonempty sets $S$ and $S^c$. A run is a maximal consecutive stretch belonging to one set. Then

$$
\boxed{\quad
\operatorname{rank}_{\mathbb C} H_{*\,S^c,S}
 = \#\{i\in S:\mathrm{next}(i)\notin S\}.
\quad} \tag{2}
$$

* **Upper bound.** Drive only $S$, meaning $X=0$ on $S^c$. In each exterior run the first load determines every other load by (1), since on those sites $Y_i^\pm=(d_i\pm c)w_i$. At most one free complex value remains per run.
* **Lower bound.** Put arbitrary amplitudes only on the last site of each interior run. Suppose the exterior loads vanish. On exterior sites both faces are zero. From there zeros propagate through each interior run until its last site. That site's outgoing face is also zero since the next site is exterior. Subtract its two faces to obtain $2cw_i=0$, then $X_i=0$. The selected columns are independent.

[The rank theorem](formal/Cuts.lean) proves both inequalities with finite-dimensional linear maps. The argument needs no invertibility of a cross block. Diagonal rescalings, phase conventions and reversal do not change its rank. Take $S=\{i,j\}$ for $N\ge4$. Rank one identifies neighbors. Rank two identifies nonneighbors. The complete set of rank-one pairs gives the circle up to reversal. This requires access to the static cross blocks or their ranks. Scalar resonance positions alone do not give those data. A tiny singular value calls for a resolution analysis before applying an exact rank test.

## 3. The price of replacing all direct links

Suppose the visible on-site terms are real diagonal and all other contributions to the effective law pass through $m$ hidden complex amplitudes. For example, an invertible hidden block $R$ gives a Schur complement $D-B^\dagger R^{-1}B$ with $D$ diagonal and $B$ having $m$ rows. On $\ker B$ the visible load is real diagonal. Section 1 forces $\dim\ker B\le1$, hence $m\ge N-1$. More generally, any linear map to $m$ amplitudes whose kernel obeys the two local alternatives has this bound. [Line.hidden_cost](formal/Wiring.lean) specializes it to the reconstructed matrix.

This counts dimensions in the one-amplitude-per-mode representation. It is neither a count of qubits in a many-body simulation nor a cost for imitating a finite table of resonance settings. Allowing direct visible links or asking only for agreement at a few settings changes the problem.

### A local realization attaining the bound

Cut the circle into a list $0,\ldots,N-1$ and let $(D X)_i=X_{i+1}-X_i$. Here $D$ denotes a difference matrix. Put $q_i$ on each of the $N-1$ gaps and set the outside values $q_{-1}=q_{N-1}=0$. The Hermitian matrix

$$
\widehat H=\begin{pmatrix}0&D^\dagger\\D&-M\end{pmatrix},
\quad
M_{ii}=d_i+d_{i+1},\qquad M_{i,i+1}=c-d_{i+1}
$$

has the conjugate lower diagonal and all other entries of $M$ zero. Its largest vertex degree is four. Add the original detunings on visible sites only. The visible rows are $w_i=q_i-q_{i-1}$. The hidden rows $DX=Mq$ say

$$X_{i+1}-X_i=(d_i+c)w_i-(d_{i+1}-c)w_{i+1}.$$

Thus every internal link holds. The outside values force $\sum w_i=0$, which supplies the missing closing link. Conversely the links uniquely fix $q_i=\sum_{j\le i}w_j$. [Local.lean](formal/Local.lean) proves this equivalence for arbitrary vector amplitudes, including the number and uniqueness of the gap values and the tridiagonal row identity.

Here $M$ is nonsingular. If $Mq=0$, take $X=0$ and $w=-D^\dagger q$. The links imply $w=W0=0$, so $q=0$. Consequently $D^\dagger M^{-1}D=H_*$. The local replacement preserves the entire visible equation, including the response to simultaneous noncommuting probes. It need not preserve the normalization, nonzero spectrum or probability that a position measurement finds the system on the visible sites. Also, constructing a path in this way uses the recovered order.

## 4. Can the local law have a genuine ground state?

The previous block matrix generally has both signs of energy. There is also a positive realization of a member of the family at the same mode count. This is a written argument with [finite checks](checks/wiring.py).

Choose a constant $d>b\cot(\pi/N)$ with $b>0$. The matrix $M$ is positive definite. Rephasing the path removes the phase of its off-diagonal entries, so its smallest eigenvalue is $2d-2\sqrt{d^2+b^2}\cos(\pi/N)>0$, using the sine modes of the path. Put $H_0=D^\dagger M^{-1}D$. Its nonzero eigenvalues are

$$
\left\{[d+b\cot(k\pi/N)]^{-1}:1\le k<N\right\}.
$$

Indeed, setting the raw load at every site to $-\lambda X_i$ in (1) makes the ratio of consecutive amplitudes $[1-(d+c)\lambda]/[1-(d-c)\lambda]$. The $N$th roots of unity give zero and the displayed eigenvalues. The largest is $\lambda_*=[d-b\cot(\pi/N)]^{-1}$. Take

$$
H_{\rm local}=\begin{pmatrix}\lambda_* I&D^\dagger\\D&M\end{pmatrix}.
$$

Its Schur complement is $J=\lambda_* I-H_0\ge0$ with a simple zero. Completing the square gives the same positivity and nullity for the full law. The visible null vector has constant magnitude. Rephase its entries to one. A detuning of $J$ corresponds to replacing the old load by $-\lambda_* I-T_i$. Divide each face by its unperturbed scalar, absorbing the null phases along the circle. With $m=|1-(d+ib)\lambda_*|^2$ the new parameters are

$$
d'=[\lambda_*(d^2+b^2)-d]/m,\qquad c'=-ib/m .
$$

In particular the ordered branch survives and its handedness reverses in the same site listing. This gives a sparse positive constraint with a simple ground state at zero detuning. There is no statement that every detuned equation stays positive or that a cooling process or a localized resident generates the ground state.
