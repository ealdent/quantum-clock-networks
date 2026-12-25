# Which local actions preserve the unmarked law?

A device can exploit clock position if it already knows which vertex is the origin. Give the device the harder task of working on every allowed input. In this model, with no access to the tracked quantum bit and no movement of the clock, **every such device is the identity on the solution space and leaves no informative record**. We can also decide the question when it can rearrange the entire clock. Three positions still forbid any action, but seven leaves on a star guarantee one.

We use the [unspecified-contact law](README.md) on a tree with $n\ge3$ and any strictly positive position weights. All link matrices are $i\mathbf n\cdot\boldsymbol\sigma$ in one convention. A permitted device is a completely positive trace-preserving map, with arbitrary independent private memory. It must return a state supported on $\mathcal K$ with probability one on each tested input. There is no postselection. A dilation retains the full environment, so this support restriction also holds on each output component. Existence of such a map is a necessary resource test for deterministic editing. It does not give a time or a mechanism to invoke it.

## 1. Even a known origin has a restriction

Suppose the input is promised to be $W_r\phi$ for a known $r$ and every carrier input $\phi$. The device may act on all switches coherently, conditioned on position, but must preserve each position and leave the carrier untouched. Equivalently its dilation is block diagonal in position and has identity action on the carrier in each block. It may use a different switch operation at every position. This is more access than reading a classical dial.

**Exact classification.** All and only the possible output waves, environment included, have components
$$
\sqrt{\pi_v/2^m}\ (T_{v\leftarrow r,x}\phi)\otimes m_x,
\qquad
m_x=a+\sum_{e\sim r}(-1)^{x_e} b_e .
\tag{1}
$$
Here $e\sim r$ means incident. The vectors satisfy
$$
\mathbb E_x\|m_x\|^2=1,\qquad
\mathbb E_x(-1)^{x_e}\|m_x\|^2=0\quad(e\sim r)
\tag{2}
$$
for uniform $x$. Every output switch remains individually fair. The output **joint** distribution can change.

**Necessity.** At $r$ the input separates into a uniform switch vector times the entire unknown carrier. The device can replace only the switch factor there, producing tags $m_x$ independent of $\phi$. Transport forces the displayed form everywhere. At $r$ the mixed differences of the tags vanish on every pair of incident bits. This excludes all Fourier coefficients involving two or more such bits, by expanding in products of signs $(-1)^{x_e}$.

For a nonincident link $f$, take its nearer endpoint $v$ and the preceding link $e$ on the path from $r$. At $v$ the pair constraint for $e,f$ gives, up to an invertible common carrier factor on the right,
$$
I\otimes\Delta_f m\big|_{x_e=0}
= U_e\otimes\Delta_f m\big|_{x_e=1}.
$$
This is an equality of maps on arbitrary carrier inputs. The two carrier matrices are linearly independent. Both differences vanish. This proves the claimed affine form. Normalization gives the first part of (2). At the neighbor across $e$, the carrier state is the mixture of $\phi$ and $U_e\phi$ with weights given by the bit probabilities. An operation confined to the switches there cannot change this mixture. Testing half of an entangled pair separates the two orthogonal alternatives and gives the other equality in (2).

**Sufficiency.** At $r$ send the uniform switch vector to the normalized tagged vector. At $v\ne r$, let $e$ be the first link from $r$ toward $v$. Preserve every switch on that path. On the remaining switches send their uniform state to the conditional vector with entries $m_x$ divided by the square root of the number of remaining words. Equation (2) normalizes it for either value of $x_e$ since every other path bit is absent from the tags. The different path words are orthogonal, so this choice extends to an isometry. Collect these isometries as a single position-controlled map.

**A positive example.** Choose any two incident links and take scalar tags
$$
m_x=\big((-1)^{x_e}+(-1)^{x_f}\big)/\sqrt 2 .
$$
Only equal settings survive, both equally likely. No filtering occurs. Every output still satisfies the full unmarked law. This can be achieved by coherent control on position. It uses the known origin and ability to act across switches. It supplies no freedom to force either bit to a specific value.

**Remove access to the clock.** Now the whole clock-carrier marginal is fixed, including blocks between different neighbors of $r$. For neighbors across $e,f$ that block on arbitrary carrier density $D$ is proportional to
$\sum_{a,b}p_{ab}U_e^a D (U_f^b)^\dagger$.
The four maps are independent by independence of each pair of matrices and tensor products. Thus the two-bit probabilities are uniform for every pair incident at $r$. The squared norm in (1) is a polynomial of degree at most two in those signs. All its nonconstant coefficients now vanish. Consequently $\|m_x\|=1$ for **every** $x$. Conversely any such tags in (1) work by the switch-only isometry $|x\rangle\mapsto |x\rangle m_x$. This proves that the correlated pair example needs clock access among these choices. It does not require writing a clock record.

An exact switch-only memory can guess the whole returned word with probability at most $(1+\deg r)/2^m$. The tag span has dimension at most $1+\deg r$, so summing the guessing effects' traces on that span gives the bound. For equality take $a,b_e$ mutually orthogonal of equal norm $1/\sqrt{1+\deg r}$. Uniform averaging of the rank-one tag projections yields the identity on the span divided by its dimension. Rescale the projections to sum to identity. This gives the claimed success, including the unavoidable ambiguity of nonincident bits.

## 2. One device for all origins

**Rigidity theorem.** For the position-preserving access of §1, a single device valid on every $W_r\phi$ acts as identity on $\mathcal K$, tensor a constant environment state in a dilation. This holds for all positive position weights. No hypothesis of nonparallel axes is needed.

Write $m_{r,x}$ for the tags from §1. For adjacent $r,s$ joined by $e$, overlap preservation gives
$$
\mathbb E_x\big[\langle m_{r,x},m_{s,x}\rangle U_{rs}^{x_e}\big]
=\mathbb E_x U_{rs}^{x_e}.
$$
Indeed $T_{v\leftarrow r,x}^\dagger T_{v\leftarrow s,x}=T_{r\leftarrow s,x}$, independent of $v$. Compare coefficients of $I,U_{rs}$ and add. The average inner product is one. Each tag family has mean squared norm one, so $\mathbb E_x\|m_{r,x}-m_{s,x}\|^2=0$. Connectivity gives identical tags for every origin. Every edge has some vertex it does not touch, since $n\ge3$. By (1) the common tag is independent of every bit. Equation (4) of the [first note](README.md) finishes the proof by linearity. A two-vertex tree is an exception, since there is no pair penalty.

**Robust version with exact transport.** Suppose (1) of the first note still holds exactly for every output but (2) there may fail. The common-tag argument used only transport, normalization and the input tests. For each bit $f$, choose a neighboring link $e$ meeting it at $v$, and use as input origin the opposite endpoint of $e$. Test an entangled carrier pair. Let $p_f$ be the probability of the double-minus fault on $e,f$ conditional on clock position $v$. The unconditional fault there is $\pi_v p_f$. Then
$$
p_f=\tfrac18\,\mathbb E_{x_{\ne f}}\|\Delta_f m\|^2,\qquad
\mathbb E_x\|m_x-\mathbb E m\|^2\ \le\ 2\sum_f p_f .
$$
The mixed amplitude has two terms with carrier factors $I,U_e$ orthogonal on the entangled probe. The double-minus projector contributes one fourth of the squared mixed difference, and averaging over the two bits contributes another fourth. This gives the first identity. In the sign expansion of $m$ the right side counts each nonconstant squared coefficient as many times as its degree. Equality holds for affine tags. This is a bound on mean wave error assuming exact transport, not a worst-case bound when the transport law itself is noisy.

## 3. Free rearrangement of the entire apparatus

Let the apparatus $A$ include clock, switches and any existing accessible registers. Only the carrier $S$ is untouched. Now arbitrary mixing of clock positions is allowed. The following test works for any finite code $\mathcal K\subseteq A\otimes S$. Choose an isometry $V$ onto it and define
$$
B_D=V^\dagger (I_A\otimes D)V,\quad
\mathcal C=\{M: MB_D=B_DM\ \text{for every matrix } D \text{ on } S\}.
$$

**Exact decision test.** A universal apparatus-only channel that preserves the code and has a nonidentity logical action exists if and only if $\mathcal C$ contains a nonscalar. In that case there is both a nontrivial unitary action and a nondestructive measurement of a nontrivial logical projection, using the apparatus. If $\mathcal C$ is scalar, the identity is the only logical action and all private outputs are independent of the logical input. These statements concern preservation on the whole code, not a promised proper subspace. A projection measurement preserves its sectors but can destroy coherence between them.

This uses established operator theory. The obstruction is a finite-dimensional instance of [Arveson's boundary theorem](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-arveson/1970s/1972_Subalgebras_of_Cstar_algebras_II.pdf), and the constructive half is closely related to [quantum error correction of observables](https://arxiv.org/abs/0705.1574). The application here is to the solution space of the new pair law. We include the proof.

**Obstruction.** Let $K_j$ be the logical operators of an induced channel $\Phi(R)=\sum_j K_j R K_j^\dagger$. Since every output stays in the code, these are obtained by restriction of a dilation to the code. Trace preservation gives $\sum_j K_j^\dagger K_j=I$. The inaccessible carrier has exactly the same reduced state for every input. Thus $\Phi^\dagger(B_D)=B_D$ for every $D$. For any Hermitian $B=B_D$,
$$
\sum_j (BK_j-K_jB)^\dagger(BK_j-K_jB)
=\Phi^\dagger(B^2)-B^2.
$$
Choose a fixed density $R$ of maximal rank. A fixed state exists by convex compactness. Tracing this equation against $R$ gives zero, so each commutator annihilates the support of $R$. Hence $\Phi(BRB)=BRB$. The fixed positive matrix $R+BRB$ cannot have larger rank by maximality after normalization. Therefore the support of $R$ is invariant under every Hermitian $B_D$. Its projection lies in $\mathcal C$. For scalar $\mathcal C$ this support is full. Every $K_j$ then commutes with every $B_D$, so each is scalar. In the dilation the output is the original input times one fixed environment vector.

**Construction.** A nonscalar in this adjoint-closed algebra yields a nontrivial spectral projection $P$ of one of its Hermitian parts. The apparatus coefficient vectors $(I\otimes\langle i|)VP\phi$ are orthogonal to all $(I\otimes\langle j|)V(I-P)\chi$ by $PB_{|i\rangle\langle j|}(I-P)=0$. Projecting onto the first span reads the logical bit. Applying a relative phase gives a unitary. More generally for any unitary $R\in\mathcal C$, replacing every coefficient of $V\phi$ by the corresponding coefficient of $VR\phi$ preserves all pairwise inner products. This defines a well-defined isometry of their span, extendible to a unitary on the apparatus. This grants coherent access to all of $A$. No localized actuator has been inferred.

## 4. Why three positions are rigid for every nonparallel pair

Name the center 0 and links 1 and 2. At the center the allowed function of settings has the orthonormal sign modes $1,z_1,z_2$ with $z_j=(-1)^{x_j}$, using uniform average. Transport to the leaves is unitary so the same mode coordinates with a qubit describe the whole code. Write $|0\rangle,|1\rangle,|2\rangle$ for these mode vectors. Define $P_j=I_3-\mathbf n_j\mathbf n_j^{\mathsf T}$, a real plane projection. For $D=\boldsymbol\sigma\cdot a$,
$$
B_D=I\otimes\boldsymbol\sigma\cdot(Ma)
+\sum_{j=1}^2\pi_j(|0\rangle\langle j|+|j\rangle\langle0|)
 \otimes\boldsymbol\sigma\cdot(P_j a),\qquad
M=I_3-\sum_j\pi_jP_j. \tag{3}
$$
To check it, conjugation by the on-rotation reflects $a$ about $\mathbf n_j$, giving $a-2P_j a$. The bit-dependent term is $z_jP_j a$. Multiplication by $z_j$ exchanges the constant and $j$ modes and sends the other nonconstant mode outside the code.

A pure carrier marginal along either sign of axis 1 requires a product with that carrier vector. Every setting with bit 2 on must then vanish, since $U_2$ does not preserve the ray. Of the three available modes only the combination $|0\rangle+|2\rangle$ survives this requirement up to scaling. The same argument exchanges axes. These four code rays must therefore be fixed by any universal apparatus channel. In an isometric dilation their environment tags agree whenever the rays overlap. The cross-axis overlaps are nonzero, so the dilation is identity with one common tag on
$$L=\operatorname{span}\{|0\rangle+|1\rangle,\ |0\rangle+|2\rangle\}\otimes S.$$
The remaining space is $w\otimes S$ with $w=(1,-1,-1)$. Compress the dilation onto the common tag to obtain a contraction $K$. It is identity on $L$ and preserves $L^\perp$. Carrier expectations between $L$ and arbitrary inputs give $P_L B_D(I-K)=0$. But at $a=\mathbf n_1$,
$$
(\langle0|+\langle1|) B_D (w\otimes I)=-\pi_2\,\boldsymbol\sigma\cdot(P_2\mathbf n_1)
$$
is invertible. Hence $K=I$ and isometry leaves no norm for another tag. This removes the position restriction without a generic-axis assumption beyond nonparallelism.

## 5. A sharp change for stars

For $k$ leaves use the center as coordinates. All mixed differences there vanish, so the only modes are $1,z_1,\ldots,z_k$. Equation (3) extends with the sum over $k$ links. Any real vector $w$ on the leaf modes satisfying
$$
\sum_{j=1}^{k}\pi_j w_j P_j=0
\tag{4}
$$
has no coupling to the constant mode under any $B_D$. Let $L_0$ be the space of such vectors, complexified. On $L_0\otimes S$ the entire family is identity on $L_0$ times a carrier matrix, with no coupling to the complement. Consequently every unitary on $L_0$ tensored with carrier identity, extended by identity elsewhere, lifts to the apparatus. So does the projection onto $L_0\otimes S$.

Real symmetric three-by-three matrices have dimension six. Thus:

- **Seven leaves** always give at least one nontrivial yes-or-no observable, for all axes and positive position weights. Six leaves need not, by §6. Seven is the first guaranteed threshold among stars with at least two leaves. This is a statement about this family of rotations.
- **Eight leaves** guarantee a sector with a two-dimensional controllable mode, allowing arbitrary logical qubit rotations there. It need not be occupied by a proposed observer.
- **Four leaves** already suffice for a tuned example. With equal leaf weights take axes $X,Y,(X+Y)/\sqrt2,(X-Y)/\sqrt2$ as unit directions. Then $P_1+P_2=P_3+P_4$ and $w=(1,1,-1,-1)/2$ works. A logical reflection changes some sharp-origin states, since a leaf origin has a nonzero coefficient on its own sign mode. It need not send an origin to another sharp origin or flip any specified physical bit.

A universal apparatus action on this example must use freedom beyond a position-preserving device, by §2. The new possibility comes from degeneracy of the information visible to the carrier. No clock reading is required for the unitary.

## 6. Exact finite certificates

For each unlabelled tree on three through seven vertices, [check.py](check.py) exhibits one assignment of rational axes and uniform weights for which the commutant is scalar. The same holds on an open dense set of axes for each such tree. The proof uses the coefficient matrix of $[M,B_D]=0$, with $D$ ranging over carrier matrix units. Write $W=[W_1\ \cdots\ W_n]$. In these nonorthogonal coordinates the matrices are
$$
(W^\dagger W)^{-1} W^\dagger(I\otimes D) W .
$$
Simultaneous similarity preserves the commutant dimension. The identity supplies one null vector. Maximally possible rank on code dimension $2n$ is $4n^2-1$.

| Vertices | Tree shapes | Certified rank for every displayed size |
|---:|---:|---:|
| 3 | 1 | 35 |
| 4 | 2 | 63 |
| 5 | 3 | 99 |
| 6 | 6 | 143 |
| 7 | 11 | 195 |

Successively adding a leaf in all ways and removing isomorphic rooted-parenthesis signatures generates all shapes because every nontrivial tree has a leaf. The script omits the common normalization, represents adjoints of determinant-one link products by their inverses, and reduces Gaussian rational entries modulo 1009 with $i$ sent to a square root of $-1$. It verifies all denominators and Gram inverses in this arithmetic. A nonzero minor there certifies a nonzero minor over the complex numbers. A deficient modular rank alone would **not** certify a deficient complex rank. The successful minor is a nonzero rational function of the real axes on a connected product of spheres, with nonvanishing Gram determinant. Its zero set has empty interior and measure zero. These finite checks make no claim about all larger trees. The seven-leaf obstruction rules out a universal extension.

[Boundary.lean](Boundary.lean) verifies the operator defect identity, enlargement of a fixed state given the support equalities, the projection criterion's block identity and star cancellation. [Rigidity.lean](Rigidity.lean) verifies the common-tag and bit-independence deductions given the reduced equations. The Hilbert-space reductions, full operator theorems, Fourier bound and density argument are written proofs.
