# A smooth internal observer with the same score

The [two-bit construction](README.md) uses sharp cell boundaries. One can remove every such boundary in the smooth comparison while retaining the $5/8$ guarantee. This version uses only three regular canonical pairs of currents, with disjoint supports on the same ray. It has finite second moments in those modes when the reference state does.

Keep $[A,B]=icI$ and write $p=wB/c$. For each of two further current pairs rescale to $[Q_j,P_j]=iI$. These are dimensionless material variables. Use the observer's **relative** phase $Z=e^{i(Q_1-Q_2)}$ and the reversible shear $R=e^{-ipP_1}$. Its sign is fixed by this convention. These are well-defined unitaries by the joint spectral calculus on commuting pairs. In the affine description all are dressed by the same geometry-dependent conjugation as the main study.

The identity
$$
R^\dagger Z R = Z e^{ip}
$$
follows by translation in $Q_1$. The same shear sends $A$ to $A+wP_1$, $Q_1$ to $Q_1+p$, preserving $p$ and $P_1$. Thus every displayed transformed quadrature has a finite second moment whenever the originals do, even for correlated states. The smooth measurement of $A$ in §2 acts by opposite finite shifts of $p$. This addresses the moments of the selected modes only. It does not establish a finite renormalized stress tensor or a realizable coupling Hamiltonian of the full theory.

Use the two-answer effect $(I+\operatorname{Re}Z)/2$ on the register in the readout convention, equivalently $(I+\operatorname{Re}(Z e^{ip}))/2$ in the source convention. The smooth alternative annihilates $e^{ip}$ and leaves both register modes alone in that convention. Its probability is exactly $1/2$ for any source. Under the unpinched hypothesis put
$$
\chi=\operatorname{Re}\langle Z\rangle,\qquad
d=\operatorname{Re}\langle Z e^{ip}\rangle.
$$
Cauchy–Schwarz in the state gives
$$
(d-\chi)^2\le|\langle Z(e^{ip}-I)\rangle|^2
\le 2(1-\langle\cos p\rangle)\le\langle p^2\rangle.
$$
Hence the scalar argument in [Ray.lean](Ray.lean) applies unchanged. Any old correlations are permitted subject to the two moments. In particular $\chi\ge3/4$ and $\langle p^2\rangle\le1/16$ suffice for equal-prior success at least $5/8$. The final effect can be evaluated as a function of the relative position, without an independent absolute phase reference. If only a sharp binary decision is allowed, threshold the two probability distributions of the observed relative phase by their likelihood ratio when the candidate states are known. Its success is at least that of the displayed randomized rule. The common unsharp effect supplies the uniform guarantee when states are unknown.

For a witness of feasibility, take two independent full-rank centered Gaussian mode states each with $Q$ variance $a=1/4$ and $P$ variance $2$, with no cross covariance. Their determinant $1/2$ is strictly above the pure-state value $1/4$. Mix both together over the **same** position offset uniformly distributed on $[-\pi,\pi]$. Each marginal phase is uniform, but $\operatorname{Re}\langle Z\rangle=e^{-a}>3/4$. The joint state is faithful because each translated pair is faithful. This is a static mixture, with no chosen moment at which any variable was initialized. The signal can also be in a full-rank mixed state with $\langle p^2\rangle=1/16$ at the cost of sufficient spread in $A/w$. The relative phase bias is the resource.

No report is conveyed by any field-only channel to an untouched, disjoint register. The observable that distinguishes the alternatives is the joint one pulled back by $R$. An interpretation in terms of a local memory readout requires precisely that physical relation. It cannot be derived by writing down a change of coordinates alone.
