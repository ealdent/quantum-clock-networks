# Are the two sharp bounds new?

**Priority review, 1 January 2027.** This review concerns [Theorems 8–10 of Paper V](release/signal-information.pdf#page=17), with natural logarithms and a fixed finite number $n\ge2$ of labels or blocks. The search found substantial prior results on both problems. It did not locate an earlier statement covering either full set of hypotheses.

| Claim | Assessment |
| --- | --- |
| Maximum weighted root fidelity at fixed positive prior and exact Holevo information | **Strongest candidate for a distinct formulation.** No earlier general weighted program located. The passage from the existing forward optimum to the inverse problem is short. Moderate confidence in the literature comparison. |
| Sharp mean for uniform or freely optimized priors | **Known in important cases.** The pure-state result follows directly from old entropy bounds. The binary mixed-state inequality is explicit in print. The general mixed-state curve looks like a potentially new application of known inequalities. Moderate confidence. |
| Minimum entropy increase at fixed sum of off-diagonal block trace norms | **Potentially new in full generality.** The function, a saturating family and the two-block specialization all have close or exact precedents. The distinction is the sum of actual block norms even when no common basis change aligns all pairs. Moderate confidence. |

Both curves have a [short common proof](#a-short-derivation-from-published-inequalities) from earlier results. [Appendix B](release/signal-information.pdf#page=24) gives the polar proof. [Appendix C](release/signal-information.pdf#page=25) derives the required finite variance comparison and gives a convex separation proof for arbitrary weights. [Lean verifies](verification/README.md#sharp-bounds-in-lean) these arguments, the graph and exponential proofs, and the attaining examples. The direct complete-graph specialization below remains a written comparison. Historical priority remains open.

## 1. Root fidelity at fixed information

[Jozsa and Schlienz, §5, PDF p. 11](https://arxiv.org/pdf/quant-ph/9911009#page=11) (1999 preprint, 2000 publication) ask for the greatest average overlap at prescribed entropy while discussing pure states and fixed probabilities. They leave the averaging convention unspecified. [A · 7](https://consensus.app/papers/jozsa-schlienz-distinguishability-of-states-and-von-neumann/w:7947571f-bfe1-4656-8c1f-c49308e0793c/) For mixed signals the extension here fixes $\chi=S(\sum_i p_i\rho_i)-\sum_i p_iS(\rho_i)$. Root fidelity is $f_{ij}=\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1$, equal to the modulus of the pure overlap. Using $f_{ij}^2$ changes the problem.

### The weighted problem

For fixed $p_i>0$, arbitrary nonnegative weights $w_{ij}$ on unordered pairs, and $0\le S_0\le H(p)$, maximize $\sum_{i<j}w_{ij}G_{ij}/\sqrt{p_ip_j}$ over real symmetric positive semidefinite $G$ with diagonal $p$, nonnegative entries and $S(G)\ge S_0$. The diagonal state is feasible. Continuity and compactness give a maximizer. Normalizing the weights only sets the scale. The [finite optimization theorem](formal/SignalInfo/Mixed/Optimum.lean) applied to the actual fidelities bounds every mixed ensemble by this maximum. In the reverse direction, interpolate an optimizer toward $vv^\top$, $v_i=\sqrt{p_i}$. Every entry weakly increases by the two-by-two minor bound. Entropy is continuous and ends at zero, so an optimal matrix exists at **exactly** $S_0$ even with zero weights. A Gram factor realizes it with real pure signals in dimension at most $n$. No fixed smaller output dimension is guaranteed.

The forward theorem is [equivalent in finite dimensions](formal/SignalInfo/GMT/Equivalence.lean) to a case of [Güneysu, Milatovic and Truc, 2013, Theorem 2.21(ii), Eq. (18), p. 18](https://arxiv.org/pdf/1306.6062#page=18). Their statement compares heat traces for a graph with a vector bundle and a scalar graph. The ensemble interpretation, optimization over all output dimensions and exact entropy interpolation require further arguments. Attribution should separate those steps from the trace theorem.

**Earlier small alphabets.** [Roga, Fannes and Życzkowski, 2010, Corollary 4 and Lemma 5, Eqs. (23)–(26), p. 4](https://arxiv.org/pdf/1004.4782#page=4) give the binary root-fidelity matrix bound at any prior, tight for pure states. [A · 28](https://consensus.app/papers/roga-fannes-universal-bounds-for-the-holevo-quantity-coherent/w:fcd70e23-30ad-426b-80d5-1945cf8ad32c/) For three labels, [Fannes, de Melo, Roga and Życzkowski, 2011/12, Conjecture 1, Eq. (17), p. 10](https://arxiv.org/pdf/1104.2271#page=10) propose the stronger prescription $G_{ij}=\sqrt{p_ip_j}f_{ij}$ exactly. Their [Proposition 7, pp. 18–19](https://arxiv.org/pdf/1104.2271#page=18) for many qubit outputs uses **squared** fidelities. [A · 1](https://consensus.app/papers/fannes-melo-matrices-of-fidelities-for-ensembles-of-quantum/w:d39db9c1-d7b7-4b90-80f0-9bbda123c7cb/) [Zhang, Wu and Fei, 2012, Theorem 3.4, p. 5](https://arxiv.org/pdf/1110.5979#page=5) require compatible polar unitaries for the triple.

The [trureturing project’s Theorem 1.4](https://github.com/the-omega-institute/trureturing/blob/a835af67c31e2424cddc6d30392785a4f2592e88/Blueprint/D5/S3/Quantum/Divergence/FannesRootFidelityHolevo.md) reports the full three-state bound. Its [merge is dated 23 October 2026](https://github.com/the-omega-institute/trureturing/commit/16055543e7a1670413370192eabd2d240bfc1014). I checked the stated scope and [audit caveats](https://www.trureturing.org/research/fannes-demelo-roga-zyczkowski-2012-root-fidelity-holevo-bound/) but did not replay that code. If accepted, it already supplies the forward comparison for three labels and, via the block representation, for three blocks. The distinction at larger $n$ matters. The actual root-fidelity matrix may be indefinite, and even positivity alone cannot justify the entropy comparison in [Paper V’s four-cycle example](formal/SignalInfo/FannesCounterexample.lean).

### The conditional mean

Set $s=\sum_i p_i^2<1$ and $A=\sum_{i\ne j}p_ip_j f_{ij}/(1-s)$. Thus we condition independent draws on unequal labels. Write $h_n(a)=-a\log a-(1-a)\log((1-a)/(n-1))$. The universal ceiling at $\chi=S_0$ is $(n\alpha-1)/(n-1)$, where $h_n(\alpha)=S_0$ and $1/n\le\alpha\le1$. Uniform priors attain it. A specified nonuniform prior can give a strictly lower maximum. Fixing $n$ matters. As $n$ grows, the attaining family approaches $A=1$ at any fixed positive $S_0$, although $A=1$ forces zero information.

**Pure signals.** The average state's rank is at most $n$. Its purity is $s+\sum_{i\ne j}p_ip_j f_{ij}^2\ge s+(1-s)A^2\ge [1+(n-1)A^2]/n$. At fixed purity the largest entropy has one large eigenvalue and equal remaining eigenvalues. [Berry and Sanders, 2003, Eq. (8) and Theorem 1, pp. 4–5, Corollary 1, p. 10](https://arxiv.org/pdf/quant-ph/0305059#page=4) give this spectral argument and credit [Harremoës and Topsøe, 2001](https://doi.org/10.1109/18.959272) for the Shannon case. Substitution gives $S_0\le h_n((1+(n-1)A)/n)$. This argument covers the free-prior pure case. Mixed-state purity does not satisfy the same identity.

**Classical outputs.** With uniform input $X$ and a classical channel to $Y$, expanding the square gives $\mathbb E[(\sum_i\sqrt{\Pr(X=i\mid Y)})^2]=1+(n-1)A$. [Sakai and Iwata, 2016, Theorem 4, Eq. (104), p. 13 and Theorem 6, p. 18](https://arxiv.org/pdf/1602.04577#page=13) treat this exact classical optimization by taking order $1/2$ at fixed conditional Shannon entropy. [P · 1](https://consensus.app/papers/sakai-iwata-relations-between-conditional-shannon-entropy-and/w:4fd9743c-c2e4-4849-951b-63422bdd6dba/) This covers commuting signals with the uniform input. Quantum outputs permit the nonorthogonal pure attaining family.

**Quantum channels.** [Hirche and Reeb, 2017, Theorem V.3, Eq. (52), pp. 8–9](https://arxiv.org/pdf/1706.09752#page=8) explicitly give the binary inverse $f\le1-2h_2^{-1}(\chi)$ with the inverse on the lower half. Their [Theorem V.1, Eq. (49), p. 7](https://arxiv.org/pdf/1706.09752#page=7) already identifies $H(p)-\chi$ with the relative entropy of the canonical block Gram state against its pinching for arbitrary priors. Eqs. (50)–(51) lower-bound $\chi$. Remark V.2 suggests reversing that comparison by lower-bounding relative entropy. This is particularly close prior work.

[Nasser and Renes, 2017, PDF pp. 2–3, Proposition 1](https://arxiv.org/pdf/1701.03397#page=3) use exactly $A$ for uniform inputs. [B · 3](https://consensus.app/papers/nasser-renes-polar-codes-for-arbitrary-classicalquantum/w:b47f58e4-fe1a-48f2-a8c2-8dd22007a91a/) [Nuradha, Mishra, Leditzky and Wilde, 2025, Eq. (5.13), p. 18](https://arxiv.org/pdf/2404.16101#page=18) identify it as average pairwise Uhlmann fidelity. Their [Corollary 5.52, p. 37](https://arxiv.org/pdf/2404.16101#page=37) concerns Petz order $1/2$ and a reversed divergence. [A · 10](https://consensus.app/papers/nuradha-mishra-multivariate-fidelities/w:cab93ab3-9aae-4de7-afac-1efbcbedd6f5/) [Mandal and Pfister, January 2026, Lemmas 8 and 20, pp. 2 and 10–11](https://arxiv.org/pdf/2601.21330#page=10) use the purity calculation for symmetric pure channels with circulant Gram matrices. Their final entropy estimate loses sharpness.

For example, the ternary uniform pure ensemble with all three inner products equal to $+1/2$ has $\chi=h_3(2/3)=0.86756$ nats. Nasser–Renes (ii) and (iii) permit $1.00575$ and $1.17436$ nats, respectively. At that same $\chi$, Mandal–Pfister’s estimate gives an upper bound of about $0.83255$ for $A$ versus the attainable maximum $0.5$. [Audenaert, 2014, Theorem 14, p. 29](https://arxiv.org/pdf/1304.5935#page=29) uses maximum pairwise trace distance. [Shirokov, 2025, Proposition 1, Eq. (12), p. 6](https://arxiv.org/pdf/2506.05335#page=6) uses distances from the average state. These are different constraints. [A · 2](https://consensus.app/papers/широков-upper-bounds-on-the-holevo-quantity-arising-from/w:8ce45739-e6ac-4e6c-95b9-fb7e8872c2c4/)

**Could channel duality and Fano's inequality suffice?** For a uniform input channel $W$, [Renes, 2017, Theorem 2 and Corollary 3, Eqs. (36) and (39), p. 8](https://arxiv.org/pdf/1701.05583#page=8) identify $\chi(W)$ with the input entropy conditioned on the dual channel's output. By [Renes, 2017, Proposition 1 and Eq. (10), p. 2](https://arxiv.org/pdf/1707.01114#page=2), this gives $\chi(W)\le h_n(P_{\rm guess}(W^\perp))$. But the argument of $h_n$ satisfies

$$
P_{\rm guess}(W^\perp)
=\max_\sigma\left(\frac1n\sum_i f(\rho_i,\sigma)\right)^2
\le\frac{1+(n-1)A}{n}.
$$

See [Nuradha et al., Definition 5.24, Eqs. (5.59) and (5.67)](https://arxiv.org/pdf/2404.16101#page=26) and [Theorem 5.33, Eq. (5.80)](https://arxiv.org/pdf/2404.16101#page=29). Since $h_n$ decreases, this comparison goes the wrong way for the sharp upper bound. Take three equally likely real unit vectors in the plane at angles $0,120,240$ degrees. Their inner products are $-1/2$, and the average state is $I_2/2$. Cauchy–Schwarz bounds the squared mean fidelity to $\sigma$ by $\operatorname{Tr}(\sigma I_2/2)=1/2$, attained at $\sigma=I_2/2$. The desired argument of $h_3$ is $2/3$.

## 2. Entropy gained by block dephasing

Let $\Delta$ keep the $n$ diagonal blocks of a density matrix $X$. Define $b=\sum_{i\ne j}\|X_{ij}\|_1$, counting both orientations. The issue is the sharp **lower** bound on $S(\Delta X)-S(X)$ at each $b$, with zero block masses, singular states and unequal nonempty subspaces allowed.

**What was already known.** [Xu, Shao and Fei, 2020, Proposition 1, Eq. (16), p. 3](https://arxiv.org/pdf/2007.09587#page=3) explicitly define this block $\ell_1$ measure. [M · 1](https://consensus.app/papers/xu-shao-coherence-measures-with-respect-to-general-quantum/w:dad32896-ba06-4285-aec6-74985e8f4356/) The range follows immediately by factoring $X=A^*A$. Writing $A_i$ for the block columns and $p_i=\|A_i\|_2^2$ for their squared Hilbert–Schmidt norms gives $\|A_i^*A_j\|_1\le\sqrt{p_ip_j}$ and $1+b\le(\sum_i\sqrt{p_i})^2\le n$. No novelty claim is warranted for the range.

**Same curve, different constraint.** [Rana, Parashar, Winter and Lewenstein, 2017, Theorem 9, Eq. (11), p. 4](https://arxiv.org/pdf/1612.09234#page=4) give precisely $\log d-h_d((1+C_R)/d)$ after changing units, where $d$ counts positive scalar diagonal entries and $C_R$ is robustness. They also give the isotropic-like equality family. Their Theorem 5 on p. 3 optimizes at fixed $\ell_1$ for pure states. [H · 79](https://consensus.app/papers/rana-parashar-logarithmic-coherence-operational-interpretation/w:f2f006cf-b859-40be-999c-0966686b8f14/) For mixed states, [Piani et al., 2016, Theorem 4, Eq. (45) and example (49), pp. 9–10](https://arxiv.org/pdf/1601.03782#page=9) prove $C_{\ell_1}/(d-1)\le C_R\le C_{\ell_1}$, with strict gaps possible. For example $(I-|+\rangle\langle+|)/2$ with uniform $|+\rangle$ in dimension three has $C_{\ell_1}=1$ and $C_R=1/2$. The desired right-hand side increases with its argument. Direct replacement by $C_{\ell_1}$ would unjustifiably strengthen Theorem 9. Where all phases align by diagonal rephasing, the uniform-vector test of the robustness constraint does give equality $C_R=C_{\ell_1}$.

**Two arbitrary blocks.** This case follows readily from [Rana et al., Proposition 1, Eq. (2), p. 2](https://arxiv.org/pdf/1612.09234#page=2). Pad to equal dimensions, rotate the two internal bases independently via the singular value decomposition of $X_{12}$, then trace out the internal register. This channel commutes with dephasing of the block label. The resulting qubit has off-diagonal element $\|X_{12}\|_1=b/2$. Relative entropy data processing gives the claimed lower bound. Equivalently, for $Z=P_1-P_2$ the quantum Jensen–Shannon divergence of $X$ and $ZXZ$ with equal weights is the entropy gain, and $\|X-ZXZ\|_1/2=b$. This is the binary Jensen–Shannon setting of [Briët and Harremoës, 2009, Theorem 14, p. 11](https://arxiv.org/pdf/0806.4472#page=11). The argument of the entropy in the arXiv Theorem 14 appears inconsistent with the preceding classical formula. Measure the positive and negative parts of the difference to preserve its full trace norm. Apply data processing and [Theorem 9, Eq. (18), p. 10](https://arxiv.org/pdf/0806.4472#page=10) with the full $\ell_1$ distance $V=2b$. This yields $1/2+V/4=(1+b)/2$, agreeing with the independent qubit reduction. With many blocks a single choice of bases need not align every pair.

**Related bounds and opposite directions.**

- [Nasreddine, November 2026 version, Theorem IV.8, p. 16](https://arxiv.org/pdf/2605.11024v3#page=16) fixes two blocks, leakage mass, a positive floor on one sector and squared Frobenius coherence. The trace norm sums singular values and is not determined by their sum of squares at higher rank. [N · 1](https://consensus.app/papers/nasreddine-sharp-entropy-cost-of-coherent-leakage-across-a/w:816fe98b-8902-44a4-a409-6aa65915e015/) [Chen and Lei, March 2026, Propositions 7–9, pp. 17–18](https://arxiv.org/pdf/2603.28712#page=17) compare trace distance, robustness and relative entropy, including a quadratic Pinsker estimate in the singlet–triplet setting. [I · 2](https://consensus.app/papers/chen-lei-construction-and-characterization-of-measures-in/w:590376f2-e1a3-4bed-b35a-be73c929ed04/) [Winter, 2025, Lemma 1, p. 2](https://arxiv.org/pdf/2510.19111#page=2) gives operator-order bounds for weighted pinching. [K · 10](https://consensus.app/papers/winter-generalised-pinching-inequality/w:1051afd5-b950-4b08-9115-eec280939cbc/)
- [Audenaert, 2005 preprint, Corollary 2, Eq. (14), p. 9](https://arxiv.org/pdf/math/0505680#page=9) bounds Schatten powers of a positive block matrix. Taking the right derivative at $q=1$ gives $S(\Delta X)-S(X)\le b\log 2$ because $(2^q-2)'_{q=1}=2\log 2$. This is an **upper** bound. It does not identify the maximum at every $b$.
- In the scalar case, $\widehat X=\sum_{ij}X_{ij}|ii\rangle\langle jj|$ is maximally correlated. Then $\|\widehat X^{T_A}\|_1-1=b$ and its relative entropy of entanglement equals the dephasing gap. [Zhu, Hayashi and Chen, 2018, Eq. (5), p. 4 and Appendix J, p. 11](https://arxiv.org/pdf/1704.02896#page=4) give the negativity identity and lower estimates from separate two-level projections. Their [2017 Theorem 1, Eq. (83), p. 17 and Corollary 9, p. 29](https://arxiv.org/pdf/1706.00390#page=17) identify the entropy and bound it above by logarithmic negativity. Those comparisons do not yield the sharp lower envelope at a given total negativity.
- [Bagan et al., 2016, Eqs. (3) and (19), pp. 2 and 4](https://arxiv.org/pdf/1509.04592#page=4) pair $\ell_1$ coherence with guessing success, and relative entropy of coherence with information obtained by measurement. [F · 4](https://consensus.app/papers/bagan-bergou-relations-between-coherence-and-path-information/w:be101a3f-ca12-4f61-94e8-7e5788a8f494/) [Gao and Yu, July 2026](https://doi.org/10.1103/ks9d-73dp) also target accessible information according to the publisher abstract. Bounds on a measurement's mutual information alone need not bound $\chi$ from above.

## A short derivation from published inequalities

The following argument is an inference from the cited sources. It explains why the two explicit curves should be assessed together. It also avoids a full graph optimization. The proof uses a comparison observable that **need not be positive**.

Let $X$ be a state on a direct sum and $Y$ a block-diagonal reference state. For each pair choose a polar contraction $U_{ij}$ such that $\operatorname{Tr}(X_{ji}U_{ij})=\|X_{ji}\|_1$, with $U_{ji}=U_{ij}^*$ and $U_{ii}=I$. For any nonnegative real unit vector $v$, set $T_{ij}=v_i v_j U_{ij}$. For a block vector $z$,

$$
\langle z,Tz\rangle \le \Big(\sum_i v_i\|z_i\|\Big)^2\le\|z\|^2,
\qquad (T^2)_{ii}=v_i^2\sum_j v_j^2U_{ij}U_{ij}^*\le v_i^2 I.
$$

Hence $T\le I$ and $\operatorname{Tr}(YT^2)\le\operatorname{Tr}(YT)=m$. The deterministic step in [Tropp, 2011 version, proof of Lemma 6.7, p. 25](https://arxiv.org/pdf/1004.4389#page=25) gives $e^{tT}\le I+tT+(e^t-1-t)T^2$ for $t\ge0$. This step precedes the zero-mean assumption's use. Thus $\operatorname{Tr}(Y e^{tT})\le1-m+me^t$. Apply [Berta, Fawzi and Tomamichel, 2017 version, Lemma 1, Eq. (4), p. 2](https://arxiv.org/pdf/1512.02615#page=2) and [Eq. (41), p. 7](https://arxiv.org/pdf/1512.02615#page=7) with $\omega=e^{tT}$ to obtain, for $a=\operatorname{Tr}(XT)\ge m=1/n$,

$$
D(X\Vert Y)\ge\sup_{t\ge0}\{ta-\log(1-m+me^t)\}
=\log n-h_n(a).
$$

The optimum uses $e^t=(n-1)a/(1-a)$, with $t=0$ at the left endpoint and a limit at $a=1$. Measurement of $T$ suffices. Neither the variational estimate nor the polar contractions require invertible states.

1. For block dephasing take $Y=\Delta X$ and $v_i=1/\sqrt n$. Then $a=(1+b)/n$ and $D(X\Vert Y)=S(\Delta X)-S(X)$.
2. For the signal problem take $X_{ij}=\sqrt{p_i p_j}\sqrt{\rho_i}\sqrt{\rho_j}$, $Y=\bigoplus_i\rho_i/n$ and $v_i=\sqrt{p_i}$. Now $a=s+(1-s)A$ and $D(X\Vert Y)=\log n-\chi$ by [Hirche–Reeb Eq. (49)](https://arxiv.org/pdf/1706.09752#page=7) with the diagonal reference reweighted from $p$ to the uniform prior. The reference change adds $D(p\Vert\mathbf 1/n)=\log n-H(p)$. Terms of mass zero vanish. Since $s\ge1/n$ and $h_n$ decreases on $[1/n,1]$, the conditional-mean bound follows.

For both, take $G=((1-c)I+c\mathbf 1\mathbf 1^\top)/n$ for $0\le c\le1$. Its first eigenvalue is $(1+(n-1)c)/n$ and the rest equal $(1-c)/n$. For uniform pure signals use $nG$ as their Gram matrix, giving $A=c$. For block dephasing embed $G$ isometrically along one vector in each block, giving $b=(n-1)c$. The endpoints are included. This calculation does not replace the arbitrary-weight variational characterization.

### How directly do older theorems imply the curves?

**The exponential estimate predates the matrix literature.** Pad the blocks with zero coordinates to equal dimensions and choose each polar factor unitary by completing the singular-vector bases. This preserves the pairings and gives $(T^2)_{ii}=v_i^2I$. Under the spectral distribution of $T$ in state $Y$, the variable $T-m$ is centered, bounded above by $1-m$ and has variance $m(1-m)$. [Hoeffding, 1963, Lemma 2, Eq. (4.18), journal p. 22](https://userpages.cs.umbc.edu/lomonaco/f08/643/hwk643/Hoeffding.pdf#page=11), crediting Bennett, gives exactly $\operatorname{Tr}(Ye^{tT})\le 1-m+me^t$ after undoing the centering.

**An existing sharp bound from two moments.** The [finite comparison in Lean](formal/SignalInfo/Sharp/Variance.lean) derives the integral inequality needed for the two curves directly, including zero-probability outcomes. Measuring $T$ also puts the problem directly under [Nishiyama and Sason, 2020, Theorem 2, p. 7](https://arxiv.org/pdf/2004.11197#page=7). Indeed $(T^2)_{ij}=v_iv_j\sum_k v_k^2 U_{ik}U_{kj}$ is $v_iv_j$ times a contraction. Trace-norm duality on each block and the maximizing choice of $U_{ij}$ give $\operatorname{Tr}(XT^2)\le a$, even though some eigenvalues of $T$ can be negative. The two outcome variances are therefore bounded by $a(1-a)$ and $m(1-m)$. The denominator in their [Eq. (185), p. 24](https://arxiv.org/pdf/2004.11197#page=24) increases in each variance. Data processing and substitution of these upper bounds give, for $u_t=(1-t)a+tm$,

$$
D(X\Vert Y)\ge\int_0^1\frac{t(a-m)^2}{u_t(1-u_t)}\,dt
=a\log\frac{a}{m}+(1-a)\log\frac{1-a}{1-m}.
$$

This is exactly $\log n-h_n(a)$ at $m=1/n$, with the continuous value at $a=1$. The quantum version appears in [Salazar, 2024, Eqs. (14) and (18)–(19), p. 2](https://arxiv.org/pdf/2404.18163#page=2). Use the variance weights $(1-t,t)$ in Eq. (14). Eqs. (6) and (9) in that preprint reverse them. The classical derivation above and [Salazar, 2025, Eqs. (5)–(6) and (24)](https://arxiv.org/pdf/2511.10817#page=3) agree on the order.

**A direct graph specialization.** Keep these unitaries, with adjoints on reversed edges. First take $v_i>0$ and $Y=\bigoplus_iY_i$ positive definite. Give the complete graph vertex masses $\mu_i=v_i^2$ and edge conductances $\mu_i\mu_j$ for $i\ne j$. In orthonormal coordinates the scalar Laplacian is $I-P$ for $P=vv^\top$. Its diagonal entries are $1-\mu_i$ and its off-diagonal entries are $-v_iv_j$. The connection Laplacian is $I-T$. With site potentials $-(\log Y_i)/t$ at time $t>0$, [Güneysu, Milatovic and Truc, 25 June 2013, Theorem 2.21(ii), Eq. (18), p. 18](https://arxiv.org/pdf/1306.6062#page=18) gives, on canceling the common factor $e^{-t}$,

$$
\operatorname{Tr}\exp(\log Y+tT)
\le \sum_i(e^{tP})_{ii}\operatorname{Tr}Y_i
= 1-m+me^t .
$$

The product of the diagonal heat kernel and vertex mass in their formula is precisely the diagonal matrix entry in orthonormal coordinates. All boundedness and summability conditions hold on this finite graph. [Gibbs' variational formula, Berta et al., Eq. (39), p. 7](https://arxiv.org/pdf/1512.02615#page=7) now gives the same lower bound on $D(X\Vert Y)$. For singular $Y$, apply the estimate to $(1-\varepsilon)Y+\varepsilon I/\dim Y$ and pass to the limit at fixed $t$. The support of $X$ lies inside that of $Y$ in both applications, since positivity forces every vector killed by a diagonal block of $X$ to be killed by $X$. Approximate $v$ by strictly positive unit vectors if needed. The intermediate $m$ need only tend to $1/n$. [Graph · 2](https://consensus.app/papers/details/w:daad90c6-62e0-4438-b820-7f7a85d1b6df/)

For one-dimensional blocks, the phases already fit [Güneysu, Keller and Schmidt, 7 January 2013, Theorem 5.3, p. 20](https://arxiv.org/pdf/1301.1304v1#page=20), cited as reference 8 by the vector-bundle paper. [Graph · 1](https://consensus.app/papers/details/w:d2ec52a8-10bf-4442-a779-b0c199f90a72/) The diagonal heat-kernel factor matters. Dropping it as in [Güneysu, 2014, Theorem 3.3(b), Eq. (25), p. 15](https://arxiv.org/pdf/1402.2452#page=15) or [Güneysu and Milatovic, 2014, Eq. (8), p. 7](https://arxiv.org/pdf/1405.0427#page=7) would leave $e^t$ after cancellation and yield only $D\ge0$. [Graph · 12](https://consensus.app/papers/details/w:0e009dcc-123b-4532-ab8f-88e2d5b5ac85/) [Graph · 17](https://consensus.app/papers/details/w:b610a54f-2b29-4659-8e11-59a0cbf83c6a/)

Thus both explicit inequalities follow from a particular graph and a single scalar optimization. The earlier theorems supply the key estimates with high confidence. The choice of observable, the constraints it represents and the sharp attaining ensembles still need to be identified. None of these derivations establishes who first stated the resulting optimizations.

### How much more is needed for arbitrary weights?

Here is a direct check using convex separation. It gives a second way to see the role of the older trace theorem. The [conditional Lean proof](formal/SignalInfo/Sharp/SeparationGMT.lean) takes the finite graph trace inequality as input. The unconditional specialization supplies the [local proof](formal/SignalInfo/GMT/Equivalence.lean) of that inequality, which uses the forward optimum.

Fix the desired positive prior $p$ and weights, and let $C$ be real symmetric with zero diagonal and $C_{ij}=w_{ij}/(2\sqrt{p_i p_j})$ for $i<j$. Write $u=\sum_{i<j}w_{ij}f_{ij}$ for the mixed ensemble's score. Use the [entropy form of the graph inequality](release/signal-information.pdf#page=22), Proposition 3(iii), with $K=\operatorname{diag}d+tC$ for arbitrary $d\in\mathbb R^n$ and $t\ge0$. It gives

$$
d\cdot p+t u+\chi\le\log\operatorname{Tr}e^K
=\max_G\{d\cdot\operatorname{diag}G+t\operatorname{Tr}(CG)+S(G)\}.
$$

The maximum here ranges over all entrywise nonnegative real density matrices, with **free** diagonal. Indeed, the Gibbs maximizer $e^K/\operatorname{Tr}e^K$ has nonnegative entries by shifting $K$ by a scalar identity and expanding the exponential.

Consider the set of triples $(\operatorname{diag}G,r,s)$ with $r\le\operatorname{Tr}(CG)$ and $s\le S(G)$ for such $G$. It is closed by compactness and convex by entropy concavity. A strict separating functional for $(p,u,\chi)$ above this set would require nonnegative coefficients on the last two coordinates, since each can decrease without bound. With a positive entropy coefficient, dividing by it contradicts the displayed inequality. A zero entropy coefficient also fails by taking the positive coefficient down to zero, since $0\le S(G)\le\log n$. Thus one $G$ has exactly diagonal $p$, score at least $u$ and entropy at least $\chi$. Interpolation and Gram realization finish the weighted result. This explains why even the strongest candidate for a distinct statement is a short consequence of known trace estimates and the signal interpretation.

## Search scope and limits

On 1 January 2027 the review used 17 initial Consensus searches requesting up to 100 results each. The nine signal searches returned 899 results with 723 distinct record IDs. The eight coherence searches returned 800 with 548 distinct IDs. Across both there were 1,174 distinct IDs, which can include multiple versions of a work. A separate Consensus search on magnetic and covariant graph Laplacians, weighted graphs and Golden–Thompson inequalities retrieved 50 records, excluded from those totals. These are retrieval counts. Screening used titles and terms, selected abstracts and the cited primary texts. The numbered links above identify fetched Consensus records by search letter and original rank. PDF page references count from the first page of the linked file.

| Search group | Terms and equivalent formulations |
| --- | --- |
| A–E | Jozsa–Schlienz, fixed entropy and average overlap, mixed Gram matrices, Holevo upper bounds, nonbinary polar codes, entropy at fixed purity, Jensen–Shannon divergence |
| F, G, O, P | Which-path information, visibility, Bhattacharyya parameter, extremal channels, average Uhlmann fidelity, Arimoto conditional entropy and posterior norms |
| H–L | Fixed $\ell_1$ and robustness, trace-norm blocks, general measurements, pinching and conditional expectations, maximally correlated states, negativity, geometric coherence and isotropic states |
| M, N, Q | Xu–Shao–Fei, coherent leakage, off-diagonal blocks, Golden–Thompson and multivariate trace inequalities |

Consensus citation tracing required a paid plan, so the forward and backward citation searches used OpenAlex. The counts below are indexed works returned per group, before cross-group deduplication. The seed links specify the OpenAlex IDs. For each group the corresponding reference query replaces the filter name `cites` with `cited_by`.

| Seed set | Citing works | References |
| --- | ---: | ---: |
| [Jozsa–Schlienz, Berry–Sanders, Fannes et al., Roga et al., Nasser–Renes conference and journal, Nuradha et al.](https://api.openalex.org/works?filter=cites:W1986693521%7CW1989253723%7CW1818834910%7CW4408894556%7CW2071087711%7CW2951550005%7CW2583650887) | 292 | 129 |
| [Xu et al., Chen–Lei, Dey et al., Nasreddine, Wang et al., Bagan et al. and two Rana et al. papers](https://api.openalex.org/works?filter=cites:W3043033928%7CW7147005739%7CW4403347950%7CW7160990067%7CW4399084895%7CW2278937565%7CW2114659717%7CW2564695586) | 601 | 213 |
| [Hirche–Reeb, Audenaert on block norms, Sakai–Iwata and Zhu et al. on negativity](https://api.openalex.org/works?filter=cites:W2726511032%7CW2125540653%7CW2276719391%7CW2606882016) | 120 | 167 |

For the [Güneysu–Milatovic–Truc article](https://api.openalex.org/works?filter=cites:W1977627955&per_page=100), the graph search also screened 16 citing titles and followed selected backward references from the article, including the scalar theorem above. OpenAlex linked 20 references. A further check of the [nine indexed works citing Salazar (2024)](https://api.openalex.org/works?filter=cites:W4400539728) did not identify either application.

Following citations led from the polar-code work to Mandal–Pfister, from Rana et al. to Zhu et al., and from Chen–Lei to [Zhong and Zhang, December 2026, Theorems 3–4, pp. 7–9](https://arxiv.org/pdf/2612.02964#page=7) on probabilistic distillation. Backward references led from Berry–Sanders to the index of coincidence, from Hirche–Reeb to the binary fidelity bound, and from block measures to the original norm definitions. Additional searches covered arXiv full text, journal and DOI records and public mathematical proof repositories. Paywalled text, citation lag, unindexed work and other terminology remain possible sources of missed precedents. Absence from this search does not establish priority.

Jason Adams directed the investigation through questions and suggestions. AI supplied the arguments, literature comparisons and draft text. Independent human review is pending.
