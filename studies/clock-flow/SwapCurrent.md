# How much circulation can two unentangled records show?

[Study 26](README.md) · [The two-record test](JointCurrent.md) · [Two sharp readings](SharpCurrent.md)

**Half the signal is always possible. The fraction one half cannot be increased in general.** Here the signal is the difference of two joint Born probabilities on distinct orthogonal rays, with one common state fitting all such comparisons. We keep both local states fixed. A second result gives a way to test the strength of the signal with two joint binary observables. They commute with the sum of the local energies even when the single-system projectors used to define the signal do not.

## Why half?

The [two-record criterion](JointCurrent.md#exact-criterion-for-arbitrary-finite-dimension) supplies real skew coefficients $B_{ij}$ with $\sum_j |B_{ij}|\le 2p_i$. Their difference from the target $A_{ij}$ is $g_i-g_j$, invisible on orthogonal projectors. Put $C=B/2$. Then $\sum_j |C_{ij}|\le p_i$.

For each unordered pair with $C_{ij}\ne0$, use total mixture weight $2|C_{ij}|$. Choose a common phase $z$ uniformly from $1,-1,i,-i$. Prepare these two vectors as a product, with $\mathrm i$ denoting the imaginary unit.

$$
\frac{|i\rangle+z|j\rangle}{\sqrt 2},\qquad
\frac{|i\rangle+\mathrm i\,\operatorname{sgn}(C_{ij})z|j\rangle}{\sqrt 2}.
$$

Their contribution gives $|C_{ij}|/2$ to each of the four diagonal entries on those labels. Its only surviving coherence and its conjugate connect $|ij\rangle$ and $|ji\rangle$, with entry $\mathrm i C_{ij}/2$ in row $ij$, column $ji$. Add probability $p_i-\sum_j|C_{ij}|$ on $|ii\rangle$. This yields exactly the stationary construction for $C$ and hence the desired half signal. The **mixture** is stationary. The local vector preparations in this decomposition can carry phase coherence. Separability alone is no guarantee that distant laboratories can prepare it without a reference.

### Why a larger universal fraction fails

Take $p=(0,1/2,1/2)$ and $E=(0,-1,1)$. The unscaled triangle sum is 1 and the full signal is feasible. At scale $t$, the empty row forces $2\operatorname{Im}\Omega_{12,21}=t$ in every realization.

The partial transpose on the second factor sends that matrix entry to row $11$, column $22$. Separability implies a positive partial transpose. This is the [Peres criterion](https://arxiv.org/abs/quant-ph/9604005), also proved here for finite mixtures of products. For $s_{ij}=\Omega_{ij,ij}$, positivity before and after this transpose implies

$$
|t|\le s_{12}+s_{21},\qquad |t|\le s_{11}+s_{22}.
$$

The four populations sum to at most one, giving $|t|\le 1/2$. The result applies to **all** states with the specified skew and marginals. A choice of unused real parts or other matrix entries cannot evade it.

## Two measurements of the triangle

For phases $|u_i|=1$, let $S_u|ij\rangle=\bar u_i u_j |ji\rangle$. This is a Hermitian unitary. It preserves the total energy of the two labels for every common spectrum. Its projectors are $(I\pm S_u)/2$. For a stationary joint state the statistic is accessible through a comparison of the two registers if these interactions are available. The registers need labels. No delay separating the measurements of the registers is required.

Write $Z(u)=\operatorname{tr}(\Omega S_u)$. For three levels let $v=(1,\omega,\bar\omega)$ with $\omega=(-1+\mathrm i\sqrt3)/2$. Then

$$
Z(\bar v)-Z(v)=\sqrt3\,(A_{01}+A_{12}+A_{20}).
$$

This equality assumes $\Omega$ fits the target on all orthogonal rays. More generally the left hand side measures the triangle of $B_{ij}=2\operatorname{Im}\Omega_{ij,ji}$ for any density matrix. Thus the two tests alone need not establish a fit in all other settings.

Every $Z(u)\le1$. If the partial transpose is positive, $Z(u)\ge0$ as well, since it is the expectation of that transpose in the unnormalized vector $\sum_i u_i|ii\rangle$. Hence all such realizations obey

$$
\sqrt3\,|A_{01}+A_{12}+A_{20}|\le 1 .
$$

The [full-rank example](JointCurrent.md#a-numerical-example-with-an-exact-proof) has triangle sum 1. Every realization at this strength is entangled. The swap as an entanglement witness has a substantial prior literature, including [Zhang and Wang](https://arxiv.org/abs/quant-ph/0601129). Here two phase choices read the specific combination that survives the freedom to adjust $g_i$.

**Interpretation.** Entanglement can be necessary to carry a strong directional signal in two stationary records. A signal of this sort can therefore be genuinely quantum while remaining a relation between coexisting systems. It does not explain how a first event produced a second one.

## Verification

* [Swaps](formal/FluxSwap.lean), [partial transpose and product mixtures](formal/FluxWitness.lean) and [the two-test identity and entanglement bound](formal/FluxTwoSwaps.lean).
* [Mixtures](formal/FluxProduct.lean), [finite common-phase average](formal/FluxPinch.lean), [two-label products](formal/FluxTile.lean), [sum of blocks](formal/FluxDecompose.lean), [half strength](formal/FluxHalf.lean) and [optimal universal fraction](formal/FluxHalfLimit.lean).
* [Numerical check](checks/record_swaps.py) independently forms the mixtures and the binary measuring unitaries, with a neutral pointer. It tests the identities on the two examples and on random systems.

The Lean construction averages over independently chosen fourth roots on all coordinates. Only their relative phase on the two selected labels matters. It splits each unordered pair's weight equally over its two listings.
