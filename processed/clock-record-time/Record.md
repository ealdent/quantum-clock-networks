# What a record proves and what it costs to read

Reconstruction of the side discussion, with assumptions made explicit. Finite-dimensional complex quantum mechanics. The statements below are mathematical claims for review. No chronology, physical trigger or choice of state by an agent is inferred from a vector, an instrument or a conditional probability.

## 1. Localizing a record by interference

Take four unordered labels of a clock. Write a pure state as a sum of label vectors times their conditional vectors in memory $M$ and exterior $E$. Include any purifying system in $E$. All four probabilities are positive. Fix label phases and normalize the conditional vectors. The calibration is

$$
\psi_0=u,\quad\psi_1=v,\quad\psi_2=(u+v)/\sqrt2,\quad
\psi_3=(u+iv)/\sqrt2,\qquad \langle u,v\rangle=0.
$$

These equations can be tested through the matrix of their inner products, the normalized off-diagonal entries of the clock density matrix up to transposition. Squared overlap magnitudes alone need not suffice. This exact matrix is the example in [Buscemi, Chiribella and D'Ariano, Eq. 9](https://arxiv.org/pdf/quant-ph/0504195). Their result concerns random-unitary decompositions. Here the additional question is where a readable distinction resides.

**Claim.** If the four exterior reductions coincide, then the memory alone can distinguish 0 and 1 perfectly. This is a binary question. The other two readings calibrate it.

Put $X=\operatorname{Tr}_M |v\rangle\langle u|$. Subtract the average of the first two exterior states from the third and fourth. The differences are $\operatorname{Re}X$ and $-\operatorname{Im}X$, where these denote Hermitian parts. Hence $X=0$. Expand $u,v$ in an exterior basis. Each coefficient vector of $u$ in $M$ is orthogonal to every coefficient vector of $v$. Projecting onto the span of the former tells them apart. Both memory states have rank $r$ equal to that of the exterior reduction, so $\dim M\ge 2r$. No ready state is imposed. A full-rank conditional memory on all of $M$ is excluded by the conclusion.

For a single decoder on an entire subspace, require the calibration and equal exterior reductions on **every** normalized superposition, with equal clock weights. Then $u=V_0\phi,v=V_1\phi$ for isometries from the solution coordinates. Polarization of $\operatorname{Tr}_M |V_1\phi\rangle\langle V_0\phi|=0$ gives zero also with independent vectors on the two sides. The same two memory support spaces now work throughout. Equality of the two diagonal exterior maps, polarized the same way, gives a stronger statement. The two lists of memory coefficients indexed by input basis and exterior basis have identical Gram matrices. They are related by an isometry between the two orthogonal spans. Up to a local change of coordinates the memory contains a two-dimensional factor with the same residual data in both branches. The full exterior condition is strong and must be justified independently. Checking individual remote bits need not establish it.

**Why four.** With unrestricted ancillary dimensions, at most three labels cannot force this conclusion from a complex Gram matrix and exterior blindness alone. Any such unit-diagonal positive matrix is a convex combination of rank-one phase matrices. To see this, for rank $r>1$ represent it by spanning unit vectors $z_i$. There is a nonzero Hermitian $H$ with $z_i^\dagger H z_i=0$ because $r^2>3$. It is indefinite since the vectors span. Move $I+tH$ to each endpoint of its positive interval and decompose the original Gram matrix into those smaller-rank alternatives. Recurse. For phases $z_{ij}$ of modulus one and mixture weights $p_j$, use $\psi_i=\sum_j\sqrt{p_j}z_{ij}|j,j\rangle_{ME}$. Both local states are identical at every label. This is the standard extremal correlation matrix argument, applied to a hidden record.

**Noise margin.** For actual normalized vectors let $\phi_2=(u+v)/\sqrt2,\ \phi_3=(u+iv)/\sqrt2$, without assuming exact orthogonality. Write $E_j$ for the exterior states. Set

$$
b=\sum_{j=2,3}\left[\|E_j-(E_0+E_1)/2\|_1+
 (1+\|\phi_j\|)\|\psi_j-\phi_j\|\right].
$$

The trace norm of $X$ is at most $b$ by expanding the two differences of outer products and using trace-norm contraction on Hermitian matrices. It is also the root fidelity of the two memory states by purification. The standard [trace distance and fidelity inequality](https://arxiv.org/pdf/1610.01664) gives optimal binary success at least $\max(1/2,1-b/2)$ at equal priors. This guarantee concerns one tested preparation. It does not automatically supply one robust decoder on an entire sector.

## 2. The cost of keeping the original constraints

Here the extra assumptions matter. Use equal weights **and the same complete clock marginal** for every normalized state in a sector $P$. The four-reading form above makes this precise. In matrix notation its encoding is

$$
W\phi=\sum_{j=0}^1 C_j\otimes V_j\phi,\qquad
C=\frac12\begin{pmatrix}1&0\\0&1\\1/\sqrt2&1/\sqrt2\\1/\sqrt2&i/\sqrt2\end{pmatrix}.
$$

$C_j$ denotes a column. The two isometries have orthogonal images by the hypotheses and polarization. The clock marginal is $C C^\dagger$, and $G=(C^\dagger C)^T$ has diagonal $1/2$, off-diagonal magnitude $\sqrt2/8$, purity $s=\operatorname{tr}G^2=9/16$ and determinant $7/32$. The transpose follows from writing kets as columns.

Allow any binary quantum instrument on the complement of the clock. Include arbitrary work systems, outcome-dependent repair and discarded outputs. It must give a report on every trial. Error $e$ is the mean of the two errors conditional on 0 and 1 with equal priors. Departure $L$ is the probability of failing $P$ on the device **over all four clock labels**, with the answer ignored. No nonzero failure proves a jump actually occurred. This is a comparison of physical constraints.

**Sharp bound, for each tested sector vector**

$$
L\ \ge\ (1-s)(1-2\sqrt{e(1-e)})=\tfrac7{16}(1-2\sqrt{e(1-e)}).
$$

**Proof.** Stack each answer's operation matrices into a single map $K_z$ with a work factor. For input $\phi$ let $X_z$ have columns $K_z V_j\phi$, and $F_z=X_z^\dagger X_z$. Thus $F_0+F_1=I_2$. The norm of the returned component for answer $z$ is the maximum overlap with an encoded normalized vector including work. The two material columns of any such vector are orthonormal. The overlap has the form $\operatorname{tr} Y^\dagger X_z G$ for an isometry $Y$. Dropping restrictions on $Y$ bounds its modulus by $\|X_z G\|_1$. Squaring, using the sum and product of the two singular values, gives

$$
\Pr(P,z)\le\operatorname{tr}(G^2 F_z)+2\det(G)\sqrt{\det F_z}.
$$

If conditional error probabilities are $p,q$, the two square roots sum to at most $\sqrt{(1-p)q}+\sqrt{p(1-q)}\le 2\sqrt{e(1-e)}$ by Cauchy–Schwarz with $2e=p+q$. Sum over $z$. Nothing requires a predetermined measurement time.

For attainment factor the material span as a bit and the original logical coordinates using $V_j$. Choose $B_0=\mathrm{diag}(\sqrt{1-e},\sqrt e)$ and interchange entries for $B_1$. On the bit use $K_z=\operatorname{polar}(G B_z)B_z$, completing the polar factors to unitaries, with identity on the other coordinates. Extend the instrument on the unused space. Its return amplitude is $\operatorname{tr}(K_z G)=\|B_z G\|_1$. This works for every input. The mathematical availability of these operations does not supply an autonomous reader. The construction may require access to the entire complement. Section 1 gives sufficient conditions for a local bit.

| Binary accuracy | Minimum departure with repair |
|---|---:|
| 100% | 43.7500% |
| 99% | 35.0439% |
| 95% | 24.6798% |
| 90% | 17.5000% |
| 50% | 0% |

**Stability of the premise.** If the tested input has the exact geometry but other states in $P$ have clock marginals within trace distance $\delta$ of its marginal, replace the lower bound $l$ by $(\sqrt l-\sqrt{2\delta-\delta^2})_+^2$. Indeed the normalized projected output in each nonempty branch is within purified distance $\sqrt{L_z}$ of the branch before projection, where $L_z$ is conditional departure. Its clock is within purified distance $\sqrt{2\delta-\delta^2}$ of the specified marginal. Use the triangle inequality and the weighted Euclidean norm across branches. The sum of branch probabilities times squared root fidelities to the specified marginal is bounded by the same two-singular-value calculation. Branches with zero return satisfy the individual bound trivially. This does not cover errors in the tested input itself.

**Several bits.** For $m$ product calibrations with identical joint clock marginal across the full code and perfect discrimination on all $2^m$ binary words, the corresponding effects $F_z$ are the diagonal word projectors. The achievable return is at most $\sum_z\langle z|(G^{\otimes m})^2|z\rangle=(9/16)^m$. Product repair attains it. The calibration uses the full product geometry, including words that are rare in the raw data. Separate single-bit estimates do not justify this power.

### What changes with access

* Direct unread binary projection on the material, with no repair, has departure exactly $1/2$ for a perfect report throughout the sector. For its sign $Z$, the probabilities of the two answers are equal on every encoded vector, hence $PZP=0$. If the worst binary error is $e\le1/2$, put $t=1-2e$. The sharp lower bound is $(1-f^2)/2$ with $f=1-\sqrt{7/8}\,t$ for $t\le\sqrt{7/8}$ and $f=\sqrt{(1-t^2)/8}$ otherwise. Compress $Z$ to the two material vectors for each input. Write it as $aI+xX+yY+zZ_{\rm bit}$ in Pauli coordinates. Then $z\ge t$ and $|a|+\sqrt{x^2+y^2+z^2}\le1$. The absolute encoded mean is at most $b+\sqrt{((1-b)^2-t^2)/8}$ for $b=|a|$. Maximize over $0\le b\le1-t$ to get $f$, giving $\|PZP\|\le f$. The mean can attain the bound by aligning the transverse component with that of $G$ and using a sign dilation of the optimizing contraction on spare dimensions. The high-accuracy case gives $1/2-e(1-e)/4$.
* If the reader can touch the clock but its operation matrices preserve every label, return is at most $[1/2+\sqrt{2+4\sqrt{e(1-e)}}/4]^2$. For each label $i$ form the unit vector $v_i$ of the square roots of the two answer probabilities. For each branch, overlap with any normalized encoded vector is bounded by the sum of the corresponding components divided by four, by equal label weights. Thus return is at most $\|\sum_i v_i/4\|^2$. Use $v_0\cdot v_1\le2\sqrt{e(1-e)}$ and the triangle inequality. Choose symmetric errors, both other vectors parallel to $v_0+v_1$, and diagonal clock operation matrices with these amplitudes for equality. At zero error this costs $(5-2\sqrt2)/8$. This operation may inspect the dial directly.

### A larger stationary sector

Call the calibrated space $I$ of dimension $k$ and let its projector be $P_I$. For a direct projective report with $N$ alternatives suppose $P_I M_y P_I=P_I/N$ for every answer. This is required **on all superpositions**. It follows in the product model above with $N=2^m$ and perfect word reports. The maps $\sqrt N M_y|_I$ are isometries with mutually orthogonal ranges. The smallest space containing all reported branches has dimension $Nk$, includes $I$, and is stable under those projections. For an allowed space of dimension $D$ the departure averaged on $P_I/k$ is at least $(1-D/(Nk))_+$, since the unread state is the normalized projector on that span. Equality holds for intermediate dimensions by taking a subspace of the span containing $I$.

This counts capacity at fixed physical dimension. No thermodynamic entropy law is implied. In fact the projector onto the enlarged span commutes with every answer. Its complement as energy yields a stationary explanation with conserved reports. Selecting $I$ rather than the enlarged span would itself need a physical explanation.

See [the binary controls](Controls.md) for what the record says about direction. [Record.lean](Record.lean) checks scalar and projector steps. [check_record.py](check_record.py) reruns the finite tests. Operator reductions, locality, existence of the encodings, fidelity arguments and physical interpretations are written proofs.
