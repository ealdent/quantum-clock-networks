# Can noisy quantum signals beat pure signals?

Alice sends one of $n$ messages with fixed probabilities $p_i>0$. For each pair she knows how similar the two allowed outputs have to be. Could she store more information by making the individual outputs mixed states? The question is about an entire family of signals. A test that distinguishes one pair can miss constraints imposed by the other pairs.

Use the **root fidelity** $f_{ij}=\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1$. For two unit vectors it is the magnitude of their inner product. Use natural logarithms. The information is the Holevo quantity

$$
\chi=S\left(\sum_i p_i\rho_i\right)-\sum_i p_i S(\rho_i),\qquad S(A)=-\mathrm{Tr}(A\log A).
$$

A receiver with one measurement is subject to further restrictions. This calculation does not assert that such a receiver can extract $\chi$ bits or nats in one shot.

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

The right side involves only one number per ordered pair of labels. The [scalar optimum](../../explainer/index.html#proof/SignalLab.certificate) for bounds below one supplies a matching $K$. A physical application must still identify the blocks, match the entropies and show the contractions exist.

[Earlier signal questions](SIGNAL_PRIORITY.md) · [Finite matrix proof](../../explainer/index.html#case/signal-information/6) · [Original optimization and scripts](../../explainer/index.html#case/curve-information/1)
