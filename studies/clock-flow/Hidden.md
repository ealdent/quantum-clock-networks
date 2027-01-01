# Can an unseen system carry a different order?

[Study 26](README.md) · [The scalar inference](Resonance.md) · [Complete matrix checks](checks/hidden.py)

**Yes, even if every scalar dial experiment succeeds.** There is also an exact way to test a proposed law in a broader model. Give different positions overlapping probe states and ask how many stationary modes remain under one specified compensation. The missing dimension is the rank of a concrete discrepancy. The compensator for a proposed scalar clock acts on the probe alone.

## 1. An indistinguishable pair of clocks

Replace the simple bare mode by a $d$-dimensional bare sector. Assume each position has the same local multiplicity $d$ and that restricting a bare encoding to a position gives $\sqrt{p_i}$ times a unitary from the hidden input, with $p_i>0$. Align those local frames. The kernel is now the constant hidden vectors. This alignment is allowed because the test probe operates independently of the hidden system. The grounded inverse $K$ has $n\times n$ blocks of size $d$. No joint diagonalization of the blocks is assumed.

Take a scalar grounded inverse $L$ for an ordered clock, with real offsets. On a hidden qubit let
$$K=L\otimes R+\bar L\otimes(I-R)$$
for any rank-one orthogonal projector $R$. The two sectors give opposite orders. A scalar instrumental addition, of any strength at any labelled site, gives identical spectra on the two sectors by complex conjugation. The real compensation responses also agree. One can take $L$ positive definite. The bare weights, scalar tests and even the count of zero modes with arbitrary real scalar contacts cannot rule this out. The same qubit comparison of [Resonance](Resonance.md) gives opposite answers in the two hidden sectors.

## 2. A single matrix challenge

Here $K$ is the **raw** grounded inverse before any subtractions. Let $L_0$ be the proposed inverse, typically $\widehat L\otimes I_d$. It may come from scalar calibration and label tests, or from an independent model. A pass certifies that candidate. Failure alone does not identify the true inverse.

Take an $n$-level external probe, one dimension per nonreference position. Choose normalized, linearly independent states $\alpha_i$ with every overlap nonzero. For example their Gram matrix can be $(1-\rho)I+\rho\mathbf1\mathbf1^\dagger$, $0<\rho<1$. In the following formulas extend the bare operators by identity on the probe.

* $X_o$ is the reference amplitude and $X$ the stack of other amplitudes. $J$ repeats $X_o$ at all $n$ sites.
* $P$ puts a stack $w=(w_i)$ of hidden vectors into the probe states, $(Pw)_i=\alpha_i\otimes w_i$. Write $Q=P^\dagger J$. It is invertible.
* $M=P^\dagger K P$ and $M_0=P^\dagger L_0P$. Their blocks are the original blocks multiplied by the overlaps $\langle\alpha_i,\alpha_j\rangle$.

Choose a real nonzero $\lambda$ such that $\lambda I+M_0$ is invertible, for example $\lambda>\|M_0\|$. Give the sites aligned additive terms
$$
T_i=\lambda^{-1}|\alpha_i\rangle\langle\alpha_i|\otimes I_d,\qquad
T_o=\Theta=-Q^\dagger(\lambda I+M_0)^{-1}Q .
$$
These are simultaneous Hermitian terms. Divide by the bare probabilities to obtain the physical dial settings. A scalar candidate needs no control or measurement of hidden states in this prescription. It requires knowledge of the multiplicity or an independent calibration of the dimension being tested.

**Test the full nullity.** For the complete detuned constraint,
$$
\boxed{\quad \dim\ker H_{\rm test}=nd-\operatorname{rank}(M-M_0).\quad} \tag{1}
$$
In particular a nullity of $nd$ is equivalent to $K=L_0$. If that candidate came from a passing ordered scalar law, its spectator extension and its product predictions follow for the whole hidden sector. Counting a single surviving mode would be insufficient.

**Proof.** Set $w=\lambda^{-1}P^\dagger X$. The nonreference rows and the sum of all rows are exactly
$$
X=JX_o-KPw,\qquad \Theta X_o=-Q^\dagger w.
$$
The second equation fixes $X_o=Q^{-1}(\lambda I+M_0)w$. Substitute into the first and apply $P^\dagger$. This gives $(M-M_0)w=0$. Conversely these expressions reconstruct a unique solution from any vector in the latter kernel, including zero. This is a linear isomorphism. The true $\lambda I+M$ may be singular. No expansion, positivity or inversion of that matrix entered. Full nullity implies every block of the masked difference is zero. All overlaps are nonzero, so the original blocks agree.

[Challenge.lean](formal/Challenge.lean) works with the actual grounded residual, including the reference row. [Nullity.lean](formal/Nullity.lean) gives the linear equivalence and the full-dimension criterion. [Match.lean](formal/Match.lean) constructs the compensator, taking the three invertibilities as hypotheses. [Tags.lean](formal/Tags.lean) proves the overlap formula and the equivalence to equality of the entire hidden operator. The rank form follows by rank-nullity.

**Only a qubit available?** Test each pair of nonreference positions with independent nonorthogonal qubit states. Leave the other sites passive. The selected rows of the inverse equations involve exactly the selected principal blocks. The other amplitudes are then uniquely fixed by the first equation. Full nullity $2d$ on each pair certifies every block if $n\ge2$. A singleton uses the same argument with one probe level. Orthogonal states fail. In the first counterexample they erase the entire discrepancy since the diagonal blocks are equal.

## 3. A tolerance statement

Use Hilbert norms in **aligned** coordinates and count singular values. Suppose the tested Hermitian constraint has a subspace of dimension $nd$ on which the residual satisfies $\|e\|\le\epsilon\|(X_o,X)\|$. This follows from $nd$ eigenvalues in $[-\epsilon,\epsilon]$. A gap for the bare grounded block gives an upper bound for $\|K\|$. Define
$$
a=\sqrt{n+1}\|\Theta^{-1}\|\|Q\|+\|K\|,\qquad
c=(n+1)\|\Theta^{-1}\|+\|K\|.
$$
If $c\epsilon<1$, then
$$
\|M-M_0\|\le\frac{a^2\epsilon}{1-c\epsilon} .
$$
For the constant-overlap example above,
$$
\|K-L_0\|\le \frac{2-\rho}{\rho}\,\|M-M_0\| .
$$
This bound controls the worst hidden input, even if it is rare. A mean survival probability with completely mixed hidden input does not provide dimension-independent control of that kind.

To verify it, split the residual into reference and nonreference parts $e_o,e_P$ and put $f=e_o+J^\dagger e_P$. The reconstruction now acquires corrections $\Theta^{-1}f$ and $J\Theta^{-1}f+K e_P$ respectively. Thus, with $x=(X_o,X)$,
$$
\|x\|\le a\|w\|+c\epsilon\|x\|,\qquad
\|(M-M_0)w\|\le a\epsilon\|x\|.
$$
The second uses $(M-M_0)w=Q\Theta^{-1}f+P^\dagger K e_P$. Since $c\epsilon<1$, the map to $w$ on the tested subspace is injective and hence onto. Eliminate $\|x\|$. For constant overlaps, the inverse mask sends $D$ to $(D-(1-\rho)\operatorname{diag}_{\rm blocks}D)/\rho$. The block diagonal part has norm at most $\|D\|$. The proof of the residual identities is in [Challenge](formal/Challenge.lean), and [NearModes](formal/NearModes.lean) verifies the subspace and error inference from the two inequalities. The norm estimates are written arguments. If residuals are measured before alignment, account for the norms of the two congruence factors. Nullity itself is unchanged.

[The checks](checks/hidden.py) compare the direct Hermitian spectra with the predicted ranks on opposite orders, generally noncommuting blocks, approximate fits and poles. The key assumptions are complete local multiplicity, independent access to the external probe, a known position decomposition and the linear additive law. More invisible states outside this model remain possible.
