# A clock interference test with a completely mixed memory

**Result.** In a finite matter truncation of the gravitational packet model, an existing bit can report the presence of coherence between two ranges of the geometric clock. This works even when the full memory is maximally mixed and correlated with geometry. In an example with no zero eigenvalues on the four active states, the optimal probability of distinguishing projection from coherence on one trial is **65%**. This result requires a stronger observable algebra than a clock reader or a gain-conserving detector has.

## 1. The observer and the geometric alternatives

Use the [fractional representation](../geometry/README.md). The geometric variable is $s=\log(u_*/L)$. Choose two smooth normalized geometric wavefunctions $f_0,f_1$ of compact support inside two disjoint bins of $s$. The labels have no chronology. For concreteness take the same smooth shape translated by a log-distance $d$. Both supports can be strictly below a cap. Write $\mathcal C$ for their span and use the Pauli operators $X_C,Z_C$ there. $Z_C$ distinguishes the bins. $X_C$ exchanges them, giving plus and minus outcomes for the two relative signs. Exchanging the names of the bins leaves $X_C$ unchanged. A specified relative mode shape and phase convention are resources.

The internal register $M$ can be a single quantum in two modes of the scalar on the ray. Retain two of the equally weighted mode functions in [the four-mode construction](../record/README.md) and use the one-quantum space of this two-mode model. The detector stress contribution to the two-sample observable is then constant. The complete memory in this example is two-dimensional. It need not have a definite value or be independent. Extra unobserved systems can be traced out for the following calculation.

Compare *the same* joint density matrix $\rho$ with
$$
\mathcal D(\rho)=\Pi_0\rho\Pi_0+\Pi_1\rho\Pi_1,\qquad
\Pi_j=|f_j\rangle\langle f_j|\otimes I_M
$$
on the code. A projective measurement of the actual bins, with the complement included, restricts to exactly this channel. Nobody is given the outcome. The support assumption concerns the geometry signal. There is no unoccupied state in the required memory. Unmodeled geometric components can be admitted as an error budget below.

## 2. What operation is being granted?

The observer uses a sharp readout of the existing material bit through the joint basis
$$
U|j,m\rangle=\frac{|m,0\rangle+(-1)^j|m,1\rangle}{\sqrt 2}.
$$
This is a swap with a basis rotation. It occupies the original four-dimensional space. The old bit is carried by geometry and has not been discarded. On the complement one can extend $U$ by the identity. The active block obeys
$$
U^\dagger(I_C\otimes Z_M)U=X_C\otimes I_M .
$$
Thus a material bit in one description is an interference measurement in the other. The gate is a relation between physical observables. Neither a time when it acts nor a preferred direction for its use follows from the mathematics. It is unitary with an inverse. The two joint hypotheses in the bit display are $U\rho U^\dagger$ and $U\mathcal D(\rho)U^\dagger$. Dephasing the geometry **in the display description** instead leaves that displayed bit unchanged. No operation on a disjoint factor can signal into an untouched memory.

**Where does the coherent comparison come from?** The gate is a matrix over the geometric operators $|f_i\rangle\langle f_j|$. On the unbounded log line the spectral functions of $S$ and of the [interior dilaton difference](../geometry/README.md) $F=G+\mathrm{constant}$ on the chosen mode code generate these operators jointly. Explicitly with $(T_a\psi)(s)=\psi(s-a)$, integration of the multiplication and shift operators gives
$$
(|f_i\rangle\langle f_j|\psi)(s)
=\int_{\mathbb R} f_i(s)\overline{f_j(s-a)}(T_a\psi)(s)\, da.
$$
The integral is well defined weakly with finite range for the chosen shapes. $T_a=e^{iaG/\hbar}$ in the sign convention $G=i\hbar\partial_s$. The central offset in $F$ is a known phase. In another matter frame the kernel is conjugated on its two ends by $U_s$ and $U_{s-a}^\dagger$. Holding the bare kernel fixed while changing matter frames could test a different apparatus.

This construction uses joint coherent access to the reading and its conjugate through the matter and geometry of the region. It is **not** obtained by reading $s$ classically and then using that number to choose a matter test. Such control is blind by [the fixed-effect theorem](../geometry/README.md). The model grants the joint algebra. It does not derive the ability of a point observer to couple those operators, implement the gate autonomously, or supply an external phase standard.

**Cap.** Both matrix units and the finite-rank gate exist on a bounded-above log interval. Compressing the displayed kernel to that interval yields exactly the same identity with wavefunctions extended by zero. This requires admitting coherent kernels within the allowed region. It does not require or give a full translation group on that interval. The uncapped derivation from a self-adjoint gain does not establish that the capped boundary theory supplies all compressed operators. The bounded kernel calculation is a conditional test under that additional access assumption.

**Gain.** $U$ generally mixes gains. It is not a physical operator in a theory imposing one exact $G=g$, nor is it available when all allowed comparisons must commute with $G$. The two smooth configurations are normalizable packets in multiple gain sectors. No global conservation law selecting a single gain is implicitly violated in the packet model. If that law is required, this example must be excluded. An observer restricted to comparisons that conserve $G$ can instead use [a biased mixed memory](../record/README.md).

## 3. Exact single-bit predictions with arbitrary old correlations

Let $c=\operatorname{tr}[\rho(X_C\otimes I_M)]$. No independence or purity enters. The two yes probabilities are
$$
p_{\rm coh}=(1+c)/2,\qquad p_{\rm proj}=1/2.
$$
If $c\ge0$ is the calibrated sign, guess coherent on yes. With equal prior odds the score is $1/2+c/4$. For unknown sign equal mixing over opposite phases can remove the entire signal. A bound on signal coherence must be justified. Postselection on a favorable memory is not part of the test.

**A genuinely mixed example.** Write
$$
\rho_{c,b}=\tfrac14(I+cX_C\otimes I_M+bZ_C\otimes Z_M),
\qquad c^2+b^2\le1 .
$$
The two traceless involutions anticommute. The eigenvalues are $(1\pm\sqrt{c^2+b^2})/4$, each twice. The old bit alone is $I/2$ and guesses the geometric bin with probability $(1+b)/2$. The projection sets $c$ to zero while leaving the bin correlation untouched. Choose $c=b=3/5$. All four eigenvalues are positive. The old bit is **80%** reliable about the bin. Its interference readout gives yes probabilities **80% versus 50%**, hence **65%** decision success. The incoming marginal on the whole memory is exactly maximally mixed. The gain/memory independence of the separate [gain-conserving calculation](../record/README.md) is not needed.

For this family the difference operator is $cX_C\otimes I_M/4$. Its positive part has trace $|c|/2$, the maximum probability gap over *all* effects, so the single-bit gate is optimal. The ideal limit $c=1,b=0$ achieves 75% with a pure geometric superposition. No binary unread projection can do better at equal prior odds, since $\mathcal D(\rho)=(\rho+Z_C\rho Z_C)/2$ makes half the alternative identical to the coherent hypothesis. This ceiling concerns two projectors, not arbitrarily many.

For errors of trace distance at most $\epsilon$ in the model source, contractivity under the pinching and unitary gives a loss in the equal-prior score of at most $\epsilon$. Even a full-support admixture of additional geometry modes therefore preserves an advantage for sufficiently small admixture. The register can remain maximally mixed.

## 4. The cost of a reliable old record

Let $D$ be twice the best guessing probability of the occupied bin from the memory minus one. The optimal binary guess is the sign of the difference of the two unnormalized conditional memory states, with any zero eigenvalues assigned either sign. Call this involution $B$. Then $D=\langle Z_C\otimes B\rangle$. Since $X_C\otimes I$ and $Z_C\otimes B$ anticommute, the square of their real linear combination is the sum of the squared coefficients times identity. Nonnegative variance gives
$$
c^2+D^2\le1,\qquad
P_{\rm swap}\le\tfrac12+\tfrac14\sqrt{1-D^2}.
$$
The boundary is attained by the displayed family. A perfect independent bin record precludes a signal in this **geometry marginal**. It does not exclude interference recoverable through a different, destructive joint test on geometry and the record. Here the gate exports the old memory into geometry. It never promises a faithful surviving copy.

Finally, the same dephasing map results from a reversible controlled sign flip with an independent, completely mixed hidden bit. Including that bit in the observer's algebra would change the problem. The claimed advantage tests for cross-bin coherence with specified alternatives. It cannot establish fundamental collapse.

[Swap.lean](Swap.lean) verifies the scaled gate rows and columns, the readout and pinched probabilities for every real matrix, the score, the variance reduction, the old memory marginal, positivity for the mixed example and its constants, and the hidden-control identity. Since all gate entries and effects are real, the probability calculations apply to the real part of any complex density matrix. [check.py](check.py) checks exact joint states, mixtures and unread-register marginals. The geometric embedding and the operational access assumptions remain written arguments.
