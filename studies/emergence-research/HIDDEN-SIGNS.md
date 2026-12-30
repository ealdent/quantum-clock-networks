# Which energy signs can a complete record miss?

Consider the particularly simple case in which the answer is initially fair and the law of the next answer depends only on the last answer and the two settings. Write $\sigma,\tau=\pm1$. Suppose the probabilities are
$$
 \Pr(\sigma_1)=\tfrac12,\qquad
 \Pr(\sigma_{j+1}=\tau\mid\text{history ending at }s\text{ with }\sigma)
                    =\frac{1+\sigma\tau C(t-s)}{2}.                           \tag{1}
$$
This specifies **every** finite record for arbitrary choices of settings, including choices made using the previous answers. It is a classical two-state Markov law with a different transition matrix for each lag.

What stationary quantum clocks can give precisely these observations? There is a sharp answer for the energy distribution reached by the first reflection. For a finite set of frequencies the **entire** reachable quantum device can be classified. A conclusion of some physical importance is that a preparation at the bottom of the spectrum and a preparation between other levels can be operationally indistinguishable by **every** allowed sequence. Neither degeneracy of the prepared energy nor a dark, unused sector is needed.

## 1. The answer

Use the stationary model of [ORIGIN](ORIGIN.md), with the full real line of settings, projective measurements, the Lüders update, a pure preparation $g$, $U_t=e^{-itH}$, $U_tg=g$ and $\ker H=\mathbb Cg$. The zero is relative to the preparation. Let $R_t=2P_t-I=U_tR U_t^*$ be the signed test. This note treats records of the test alone. A final additional projection onto $g$ is a materially different resource, studied in [RETURN-TEST](RETURN-TEST.md).

**Admissibility.** There is such a realization of (1) exactly when $C$ is the cosine transform of a probability measure $\nu$ on $(0,\infty)$. Equivalently it is a real continuous even positive definite function with $C(0)=1$ and vanishing long-run average.

**Classification of signs.** Let $\mu$ be the spectral probability measure of $Rg$. The following list describes **all** possibilities.

1. Its pushforward by $x\mapsto |x|$ is $\nu$.
2. Put each atom of $\nu$ wholly at one of the two signed energies. No nonempty finite set of the chosen signed atomic energies may sum to zero. Each energy in the set counts once.
3. Split the nonatomic part between positive and negative energies in any measurable proportions.

The physical vector $P_0g=(g+Rg)/2$ has half its normalized probability on the occupied line and half in this signed law. All positive signs always work, giving a genuine ground clock. When there are $k$ distinct atoms and no continuous part, the reachable dimension is **exactly $2^k$** and the yes rank is $2^{k-1}$. For each allowed choice the levels are the subset sums, with multiplicities. They are unique on the reachable part up to a unitary fixing the prepared ray and all aligned labels. If there are no signed subset resonances, the $2^k$ choices give $2^{k-1}$ classes after simultaneous conjugation. The pure-point statement also has a countable version, with basis indexed by finite subsets. For a continuous component we classify the visible **measure**, without asserting uniqueness of all multiple-time correlations.

**Finite certification.** [MARKOV-DEPTH](MARKOV-DEPTH.md) gives the least depth needed to check (1) for finitely many frequencies. [RECORD-RANK](RECORD-RANK.md) gives the more general Lean result without a time parameter. [LAST-LEVEL](LAST-LEVEL.md) treats a failure on the last required observation. [Independent finite examples](verification/hidden_signs.py) test every sign choice on two small spectra using exact polynomial identities.

## 2. Why a classical transition rule forces an operator algebra

Let $E,F$ be specified outcome projections at two readings and let $a$ denote the transition probability in (1). The reversed transition has the same probability because $C$ is even. Evenness also follows from two readings by the real Gram identity. For any unnormalized prefix vector $w$, let $v=Ew$. The next answer and the next two answers give
$$
                  \|Fv\|^2=a\|v\|^2,\qquad
                  \|EFv\|^2=a^2\|v\|^2.
$$
Hence $\|EFv-av\|^2=0$. This uses the joint law without dividing by the prefix probability, including at zero probability. Since the prefix vectors span a dense subspace of the reachable space, $EFE=aE$ there. The same argument applies to the opposite outcome of $E$. In the two diagonal blocks of $R_s$ the diagonal of $R_t$ is therefore $C(t-s)R_s$. Equivalently
$$
                 R_sR_t+R_tR_s=2C(t-s)I.                         \tag{2}
$$
The converse holds by taking diagonal blocks for both signs. Thus (2) together with unbiasedness is equivalent to the complete law. Restricting the table to a finite depth would justify the vector equation only for prefixes with room for three more tests.

The pair transition rule fixes $C(t-s)=\operatorname{Re}\langle R_sg,R_tg\rangle$. Fairness gives $\langle g,Rg\rangle=0$. Simplicity of the occupied line rules out any zero spectral mass for $Rg$. The spectral theorem and Fourier uniqueness give the stated necessary condition on $C$. Conversely for any such $\nu$, the construction in section 4 works with all frequencies positive.

## 3. Atomic obstruction

Real linear combinations $R(f)=\sum a_t R_t$ satisfy
$$
                  R(f)^2=\left\|\sum a_tR_t g\right\|^2 I .
$$
Thus the correspondence from the real first-vector space to self-adjoint operators extends **isometrically in operator norm**. Orthogonal real unit vectors give anticommuting involutions. This is the Clifford algebra of the real orbit. The covariance acts on it by translating vectors.

For each absolute frequency atom $\omega$, the orbit has a real rotating plane. This can be seen by projecting the orbit onto the two signed eigenspaces and taking cosine and sine means in the real span. Normalize to orthogonal cosine and sine directions. There are no assumptions on the number of other modes. Write $A_\omega,B_\omega$ for the corresponding involutions, choosing the sine direction so that
$$
 C_\omega=(A_\omega+iB_\omega)/2,\qquad
              U_t C_\omega U_t^*=e^{-it\omega}C_\omega .
$$
One can always choose this convention by changing the sign of $B_\omega$. Each $C_\omega$ squares to zero, $C_\omega C_\omega^*+C_\omega^* C_\omega=I$, and all cross anticommutators between different modes and their adjoints vanish. These follow by multiplication from (2).

The two complementary projections $C_\omega^* C_\omega$ and $C_\omega C_\omega^*$ preserve the occupied line. Thus precisely one of $C_\omega g,C_\omega^* g$ has norm one, the other is zero. The cosine direction acts on $g$ as their sum. Since the atomic component of $Rg$ at zero date is $\sqrt{\nu\{\omega\}} A_\omega g$ in this convention, the visible mass has a single sign. Denote by $D_\omega$ the choice of $C_\omega,C_\omega^*$ acting nontrivially on $g$ and by $s_\omega\omega$ its signed frequency.

For a finite subset $F$, apply the $D_\omega$ in a fixed order to $g$. Each step preserves the norm because its initial projection commutes with the other modes and is one on $g$. The resulting states have distinct simultaneous eigenvalue lists under the occupation projections $D_\omega D_\omega^*$, so are orthonormal. Their energies are $\sum_{\omega\in F} s_\omega\omega$. A nonempty zero sum contradicts simplicity.

In the pure-point case their closed span is invariant under every $D_\omega$ and adjoint by the same anticommutation rules. It contains every question applied to every such vector by the operator-norm convergence at the start of this section. Conversely the $D_\omega$ and adjoints are in the closed complex span of tests, so all the subset vectors are reachable in the closed linear sense. This proves the dimension and uniqueness assertions. The rank follows because a nonzero unit direction perpendicular to a given reading anticommutes with that reading and exchanges the two eigenspaces.

## 4. Construction including continuous spectra

Take any signed $\mu$ on the list. Use the complex one-particle space $K=L^2(\mu)$, $f_t(x)=e^{-itx}$ and the antisymmetric Fock space
$$
                   \mathcal H=\mathbb Cg\oplus\bigoplus_{m\ge1}\bigwedge^m K .
$$
Use multiplication by $e^{-itx}$ on $K$ and its product on each exterior power. Let $R_t$ be exterior creation by $f_t$ plus its adjoint, with the usual normalization of the exterior product. The canonical anticommutation relations give (2) because the real part of the one-particle inner product is $C(t-s)$. The vacuum $g$ gives fair first answers and $R_t g=f_t$. The group is strongly continuous by dominated convergence on each summand and truncation of the direct sum.

The fixed subspace on a positive particle sector is supported where $x_1+\cdots+x_m=0$. The part with any nonatomic coordinate has product measure zero, by integrating in that coordinate. Repeated atoms vanish under antisymmetry. Distinct atoms cannot sum to zero by assumption. Thus the occupied line really is simple, even if the continuous spectrum accumulates at zero. For all-positive signs the generator is nonnegative. Complex linear combinations of the $f_t$ are dense by Fourier uniqueness. Acting successively on the vacuum and subtracting contractions generates all exterior powers, so this construction is cyclic.

This is a Hilbert-space representation. It does not assume that an odd fermionic field can be measured in a laboratory subject to a parity superselection rule. The finite version can use ordinary qubits. For an ordering of the frequencies, use $Z$ on preceding qubits and $X$ or $Y$ on the current one to realize the anticommuting pairs.


## 5. Exactly how much internal motion can the same record support?

Assume $M_2=\int\omega^2\,d\nu<\infty$. Use the minimal-change comparison of neighboring yes spaces in [COMPARISON](COMPARISON.md#4-the-measured-change-including-the-comparison-convention). In the rotating basis the generator on the yes space is the compression $h=PHP$, where $P=P_0$. Take $u=\sqrt2 Pg$. The squared speed of the conditional ray in the Fubini–Study convention with angle $\arccos|\langle u,v\rangle|$ is
$$
              \boxed{\quad
              \operatorname{Var}_u(h)=
                \frac14\left(M_2-\left(\int x\,d\mu(x)\right)^2\right).
              \quad}                                                              \tag{3}
$$
In fact $R_tg$ is norm differentiable and the isometry of section 3 makes $R_t$ operator-norm differentiable. The derivative $L$ at zero satisfies $LR+RL=0$ and $L^2=M_2I$ by (2). The domain of $H$ is preserved by $R$ by differentiating $U_t R=R_t U_t$. The off-diagonal blocks of $H$ for $P$ are bounded by the commutator, so removing them is a bounded self-adjoint perturbation and gives the two self-adjoint compressions on their natural domains. Also $H Rg=i L g$, whence $\langle H Rg,R H Rg\rangle=-M_2\langle g,Rg\rangle=0$. Thus $\|P H u\|^2=M_2/4$ and $\langle u,Hu\rangle=\int x\,d\mu/2$. This proves (3). Other comparison rules can change the meaning of internal motion.

There is an explicit range even for an infinite measure support. Write $m_c$ for the **first absolute moment** of the nonatomic part and $p_\omega$ for the atomic weights. The admissible first moments are precisely
$$
 \bigcup_{s\ {\rm allowed}}\left[\sum_\omega s_\omega p_\omega\omega-m_c,\
                                  \sum_\omega s_\omega p_\omega\omega+m_c\right].
$$
For a point of the interval, take the requisite constant split of the continuous mass. Insert these values into (3). The minimum comes from putting everything on one side. The maximum comes from the allowed value closest to zero. It exists since the atomic sign assignments form a closed subset of a compact product, by exclusion of finite zero sums, and the sum converges uniformly. For pure point spectra the set of speeds need not be an interval.

**Example.** Take equal weights at $1,3$. The all-positive clock has levels $0,1,3,4$ and the mixed-sign example $0,1,-3,-2$. Both are four-dimensional with simple spectrum and rank-two yes spaces. They give the same $C(t)=(\cos t+\cos3t)/2$, every history in (1), and the same static law of every real weighted sum by (2). One has squared speed $1/4$, the other $1$. More generally the ratio of the speeds for equal weights at $a,b>0$, $a\ne b$, is $(a+b)/|a-b|$, with no universal bound.

For two signed frequencies $a,b$ with weights $p,1-p$, choose the one-particle basis $x=(\sqrt p,\sqrt{1-p})$, $y=(-\sqrt{1-p},\sqrt p)$. In the yes basis $(g+x)/\sqrt2,(y+x\wedge y)/\sqrt2$, the compressed generator is
$$
 \frac{pa+(1-p)b}{2}I+
 \begin{pmatrix}
     0&\sqrt{p(1-p)}(b-a)/2\\
     \sqrt{p(1-p)}(b-a)/2&(1-p)a+pb
 \end{pmatrix}.
$$
Its gap $\sqrt{(1-p)a^2+p b^2}$ is independent of the signs even though its survival contrast depends on them. All unobserved levels have been removed in deriving this. The same clock period and the same internal oscillation frequency need not give the same size of change.

For an absolutely continuous example take uniform weight on $[1,2]$. The same complete classical record permits every squared speed from $1/48$ to $7/12$. For a single absolute atom the speed is always zero under simplicity. In that case continuously mixing signs, as one could do in a superposition of sectors at a degenerate occupied level, would be an invalid competitor.

## 6. What the literature already supplies

* The projection condition $EFE=aE$ for a state-independent transition and the geometry of isoclinic subspaces have precedents in [Niestegge](https://arxiv.org/abs/2110.12754) and [Kribs, Mammarella and Pereira](https://arxiv.org/abs/1912.10100). [Fritz](https://arxiv.org/abs/1005.3421) and [Budroni et al.](https://arxiv.org/abs/1302.6223) study the geometry and constraints of sequential correlations. The use of anticommuting observables to realize vectors with a prescribed real Gram matrix is classical.
* The creation and annihilation relations and Fock-space constructions are standard, see [Dereziński](https://arxiv.org/abs/math-ph/0511030). Spectra of fermionic second quantizations are studied by [Futakuchi and Usui](https://doi.org/10.1016/S0034-4877%2814%2960054-9). The exclusion of repeated modes is intrinsic to exterior powers.
* The candidate contribution is the inverse classification under one occupied line, including the exact atomic sign condition, freedom for the nonatomic mass, and what those distinctions imply for a conditional time evolution observed only through (1). [STATIC-SPLITS](STATIC-SPLITS.md) explains why even a complete family of **static** distributions with this same $C$ has a different classification. [RECORDS](RECORDS.md) explains how a ground assumption eliminates the signed ambiguity. These comparisons do not establish historical priority.

