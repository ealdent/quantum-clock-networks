# Can noisy quantum signals beat pure signals?

Alice sends one of $n$ messages with fixed probabilities $p_i>0$. For each pair she knows how similar the two allowed outputs have to be. Could she store more information by making the individual outputs mixed states? The question is about an entire family of signals. A test that distinguishes one pair can miss constraints imposed by the other pairs.

**No, for finite output spaces with no dimension cap.** For a fixed prior, [SignalRead.replace_noise](../../explainer/index.html#proof/SignalRead.replace_noise) replaces every finite noisy source by $n$ real unit vectors. Every pair is at least as similar. The information is at least as large. The vectors can depend on the prior. The theorem designs a different source. It does not supply a physical channel taking each original state to its replacement.

**Why can a mixed clock still win?** In the [clock experiment with failed preparations](KEPT_READINGS.md), the sender must produce one orbit with a motion limit. Successful signals and failures together must give the calibrated state. Replacing the signals by real vectors can break both requirements. The clock experiment also measures the probability of a correct guess after one measurement, a different objective.

Use the **root fidelity** $f_{ij}=\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1$. For two unit vectors it is the magnitude of their inner product. Use natural logarithms. The information is the Holevo quantity

$$
\chi=S\left(\sum_i p_i\rho_i\right)-\sum_i p_i S(\rho_i),\qquad S(A)=-\mathrm{Tr}(A\log A).
$$

A receiver with one measurement is subject to further restrictions. This calculation does not assert that such a receiver can extract $\chi$ bits or nats in one shot.

For a **fixed two-level output**, [the qubit bound](QUBIT.md) gives the sharp ceiling when only one average of squared root fidelities is known. Its proof uses both eigenvalues explicitly.

## Why a loop is a real issue

For two noisy signals one can align purifications to achieve their fidelity. Along a chain one can do this successively. Closing a loop can demand two incompatible choices for the same purification. The [original derivation](../../processed/curve-information/Fidelity.md) instead assigns an operator to **each pair**. The proof below uses that idea and gives a finite-dimensional route to the required exponential estimate without assuming a matrix trace inequality.

## Relative entropy after a measurement

This step proves a known data-processing inequality for a basis measurement. Let $X$ be a density matrix and $Q$ a positive reference, allowing unnormalized $Q$ and zero eigenvalues, with $X$ supported on the support of $Q$. Use their eigenvalues $x_i,y_j$ and the unitary change of basis $U$ from $X$ to $Q$. In a measurement basis the diagonal weights are $a_k,b_k$.

[SignalRead.measured](../../explainer/index.html#proof/SignalRead.measured) proves

$$
\sum_k a_k\log(a_k/b_k) \le
\sum_{ij}|U_{ji}|^2 x_i(\log x_i-\log y_j).
$$

Terms with zero weight contribute zero. For $0<t<1$ put $d_t(x,y)=(1-t)y+tx$. The function
$x\log d_t(x,y)-t(x-y)$ has derivative $(1-t)(x-y)^2/d_t(x,y)$. For $x=y=0$ use zero. Its difference between the endpoints is $x\log(x/y)-x+y$. The linear terms cancel when summing the two sides.

To compare derivatives, let $U=VW$ with the intermediate basis the measurement basis. Choose $z_k=(a_k-b_k)/d_t(a_k,b_k)$, with zero for $0/0$, and $Z=V\,\mathrm{diag}(z)\,W$. Completing a square gives

$$
2(x_i-y_j)\mathrm{Re}(\overline{U_{ji}}Z_{ji})-d_t(x_i,y_j)|Z_{ji}|^2
\ \le\ |U_{ji}|^2 (x_i-y_j)^2/d_t(x_i,y_j).
$$

On summing, unitarity turns the left side into $\sum_k(a_k-b_k)^2/d_t(a_k,b_k)$. The [basis calculation](../../explainer/index.html#proof/SignalRead.evaluate) and [slope comparison](../../explainer/index.html#proof/SignalRead.compare) give the inequality, including the endpoints by continuity on the support.

Measure in the eigenbasis of any Hermitian $T$. Apply the scalar Gibbs inequality there and obtain the [weighted Gibbs bound](../../explainer/index.html#proof/SignalRead.gibbs)

$$
S(X)+\mathrm{Tr}(X\log Q)+\mathrm{Tr}(XT)\le\log\mathrm{Tr}(Qe^T).
$$

The reference log is evaluated only on its support. This avoids a divergence from taking the logarithm of zero.

## One contraction per pair

Use a density matrix $\Gamma$ split into $n$ equal-sized blocks, and a basis within each label in which the diagonal block is $p_i\,\mathrm{diag}(q_i)$ for a probability vector $q_i$. Take $Q$ diagonal with entries $q_{ia}$. For a real symmetric $K$ with nonnegative off-diagonal entries, form the Hermitian block matrix $T_{ij}=K_{ij}U_{ij}$ with $U_{ii}=I$, $U_{ji}=U_{ij}^\dagger$, $\|U_{ij}\|\le 1$. Here $U_{ij}$ is a separate contraction for each pair.

Add a multiple of the identity to make the scalar diagonal nonnegative. The norm of every block of every positive integer power of the shifted test is bounded by the corresponding scalar entry of the shifted power. Expand the exponential and cancel the shift. The [archived walk bound](../../explainer/index.html#proof/InformationGraph.domination) and [new block comparison](../../explainer/index.html#proof/SignalRead.normed_shift) imply $\mathrm{Tr}(Qe^T)\le\mathrm{Tr}\, e^K$.

If $\mathrm{Re}\,\mathrm{Tr}(\Gamma_{ij}U_{ji})\ge\sqrt{p_i p_j}c_{ij}$, the [block entropy theorem](../../explainer/index.html#proof/SignalRead.block_bound) therefore gives

$$
S(\Gamma)-\sum_i p_i S(\mathrm{diag}(q_i))
\le \log \mathrm{Tr}\, e^K - \sum_i p_i K_{ii}
-2\sum_{i<j} K_{ij}\sqrt{p_i p_j} c_{ij}.
$$

The right side involves only one number per ordered pair of labels. The [scalar optimum](../../explainer/index.html#proof/SignalLab.certificate) for bounds below one supplies a matching $K$.

## From actual states to a matching source

Choose an eigenbasis $V_i$ of $\rho_i$ with eigenvalues $q_i$. Put $A_i=\sqrt{\rho_i}V_i$ and concatenate the matrices $\sqrt{p_i}A_i$ side by side into $B$. The [block density matrix](../../explainer/index.html#proof/SignalRead.Ensemble.diagonal) is $\Gamma=B^\dagger B$. Its diagonal blocks have the required form. Since $BB^\dagger=\sum_i p_i\rho_i$, equality of nonzero spectra gives [exactly the desired information](../../explainer/index.html#proof/SignalRead.Ensemble.split) on the left.

For each pair take $X=\sqrt{\rho_i}\sqrt{\rho_j}$. A [polar contraction](../../explainer/index.html#proof/SignalRead.polar) $R$ with $\mathrm{Re}\,\mathrm{Tr}(XR)=\mathrm{Tr}\sqrt{X^\dagger X}$ exists even for singular $X$. Invert only the positive singular values. Set $U_{ji}=V_j^\dagger R V_i$ for one orientation of each edge and use its adjoint for the other. This [attains the root fidelity](../../explainer/index.html#proof/SignalRead.Ensemble.all_edges) on each pair. Thus [SignalRead.Ensemble.mixed_bound](../../explainer/index.html#proof/SignalRead.Ensemble.mixed_bound) applies to actual signals in every finite dimension.

The [sharp maximum](../../explainer/index.html#proof/SignalRead.optimum) is

$$
\max_G S(G),\qquad G=G^\top\succeq0,\quad G_{ii}=p_i,\quad
G_{ij}\ge\sqrt{p_i p_j}\,c_{ij}\quad(i\ne j).
$$

For symmetric $c_{ij}<1$ off the diagonal an optimal $G$ is positive definite with $K=\log G$ an admissible test. The trace of its exponential is one. Every term with $K_{ij}>0$ off the diagonal has a tight constraint. Substituting this test reduces the upper bound to $S(G)$. For thresholds up to and including one [subtract $1/(k+1)$](../../explainer/index.html#proof/SignalRead.closed_bound) from each threshold. A convergent subsequence of optimal $n\times n$ matrices gives a feasible limit by entrywise convergence. Continuity of the entropy gives the same upper bound at the limit for every allowed source. Only the small scalar matrices need compactness.

Finally factor $G=A^\top A$ over the reals. Divide column $i$ by $\sqrt{p_i}$ to obtain a [real unit vector](../../explainer/index.html#proof/SignalRead.real_signals). Its absolute overlaps meet the bounds, and its weighted Gram matrix is $G$. This attains the maximum. For the replacement theorem take $c$ equal to the original root fidelities. Lean checks their [symmetry](../../explainer/index.html#proof/SignalRead.root_symm) and [upper bound](../../explainer/index.html#proof/SignalRead.root_le).

## What if some comparisons were never made?

Suppose Alice needs signals 1 and 2 to look alike, and 2 and 3 to look alike, with no direct requirement on 1 and 3. The constraint for the missing edge should disappear entirely. For a real positive semidefinite Gram matrix, $-\sqrt{p_i p_j}\le G_{ij}$ already holds. The [free-entry check](../../explainer/index.html#proof/SignalRead.free_entries) fills missing edges with $c_{ij}=-1$. This lets the scalar program consider negative entries there. The [graph theorem](../../explainer/index.html#proof/SignalRead.graph) proves that **some maximizing matrix has every entry nonnegative**, even the free ones.

## How much can a near-optimum differ?

There is exactly one maximizing **scalar matrix**. This includes singular optima, where the logarithm used in the first part need not exist as a finite matrix. For any feasible $H$ and optimal $G$,

$$
\sum_{i,j}(G_{ij}-H_{ij})^2 \le 2[S(G)-S(H)].
$$

Thus a certified gap of $0.00005$ nats puts the whole matrix within $0.01$ in Frobenius norm. This compares scalar solutions only. An ensemble with extra systems can have many different physical implementations.

Here is a proof using the [entropy series](../../explainer/index.html#proof/SignalInfo.seriesEntropy_hasSum). Subtract from $n-1$ the sum of $\mathrm{Tr}[(I-G)^k]/[k(k-1)]$ over $k\ge2$. Each summand is convex. Retaining the convexity gap of the quadratic term alone gives the [interpolation estimate](../../explainer/index.html#proof/SignalRead.strong_entropy)

$$
S((1-t)G+tH)\ge (1-t)S(G)+tS(H)+
\tfrac12 t(1-t)\sum_{i,j}(G_{ij}-H_{ij})^2.
$$

The left side cannot exceed the optimum. Divide by $t>0$ and take arbitrarily small $t$ to get the [loss estimate](../../explainer/index.html#proof/SignalRead.loss). Setting the loss to zero gives [uniqueness](../../explainer/index.html#proof/SignalRead.unique). The factor two suffices for this estimate. No optimality of the factor is claimed.

**Scope.** Allowing more output dimensions can matter. Specifying exact fidelities changes the problem. In particular the four-state counterexample to an exact absolute-value formula is compatible with this optimum under inequalities. The [separable infinite-dimensional extension](../../processed/curve-information/Fidelity.md) uses a separate approximation in the notes. The Lean proof here covers arbitrary finite dimensions.

[Earlier signal questions](SIGNAL_PRIORITY.md) · [Finite matrix proof](../../explainer/index.html#case/signal-information/6) · [Noisy sources](../../explainer/index.html#case/signal-information/7) · [Original optimization and scripts](../../explainer/index.html#case/curve-information/1)
