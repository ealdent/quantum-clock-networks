# From static measurements to an energy spectrum with a sign

**What would count as evidence for a clock in a stationary world?** Imagine a collection of labelled binary questions. Their labels carry no dates. For any real weighted sum of the questions, one has its first few moments in the same preparation. No sequence of earlier and later outcomes is supplied. When can these data be explained by a single evolving question? Can they require the prepared state to have energies *both above and below it*?

For finite-rank pair data there is an exact answer through degree three. The labels themselves first have to admit time shifts. If they do, two positive matrix inequalities describe all possible signed spectra seen by the question. They allow competing systems of unbounded dimension, and **every feasible point has a finite physical realization**. This gives a number, the smallest possible fraction of the excitation weight on the less populated side of the preparation. A positive number excludes a ground-state clock regardless of the choice of time orientation.

There is a sharper result in [the fourth-moment study](HIDDEN-LINE.md). In a class identified directly from the data, one extra moment fixes the signed spectrum up to simultaneous reflection. The test uses the minimum norm of a convex combination of vectors reconstructed from the data. For an important subclass it determines all future ordered probabilities too. [A counterexample](FIFTH.md) explains why a qualification on the data matters.

These are candidate research results. The principal limitations are completeness of the undated label space, exact statistics, finite rank of the second moments, and a specified measurement model. A real time parameter for the labels and an energy ordering relative to a prepared state are different conclusions. Neither shows that an event occurs, that a particular sequence is experienced, or that entropy increases.

## 1. Model and checks on the supplied data

Take a set $X$ of at least two possible readings, plus the skip label $*$ denoting the identity. For every finitely supported real coefficient list $z$ on these labels, supply $m_k(z)$ for $1\le k\le3$. Interpret them as the moments of
$$
        Q_z=z_* I+\sum_{x\in X}z_x P_x
$$
in a unit vector $g$, where each $P_x$ is an orthogonal projection. This access is stronger than knowing the individual distributions of each binary question. [ERASED](ERASED.md#1-information-in-the-parity-bit) gives an operational alternative using only the final parity bit of independent randomly chosen projective tests. In that implementation there are successive operations in the laboratory. The static formulation instead assumes direct access to the combined observable. Neither protocol is supplied a timeline for the labels.

We ask for $P_{f(t)}=U_t P U_t^*$ on a complex Hilbert space, $U_t=e^{-itH}$ strongly continuous, $U_tg=g$ and $\ker H=\mathbb Cg$. Energies are relative to the occupied line, in angular units. They may have either sign. The whole label set must be covered. The readings are distinguished by $P_xg$, an explicit restriction. A clock with physically distinct settings at the same first vector requires a different input model. A **ground clock** also has $H\ge0$ for some orientation. Inner products are complex linear in the second slot. Parentheses denote the real inner product.

**First check.** The proposed moments are homogeneous polynomial forms on each finite sublist and consistent under restriction and insertion of the identity. Set $m_0=1$. Adding $c$ to the identity coefficient must give $\sum_{j=0}^k\binom kj c^{k-j}m_j$. Require common first moment $0<p<1$ for actual questions, $m_k(e_x)=p$ and $m_k(e_*)=1$, where $e_x$ denotes a single coefficient one. Polarize $m_2$ to get a real positive semidefinite Gram kernel of finite rank. Write its canonical real space as
$$
 K=\operatorname{span}_{\mathbb R}\{g,v_x:x\in X\},\qquad
 v_*=g,\quad (g,v_x)=\|v_x\|^2=p,\qquad y_x=v_x-pg .
$$
Here $v_x$ stands for $P_xg$. In particular $m_2(z)=\|\sum z_x v_x\|^2$ including the skip term. Require $d(x,x')=\|v_x-v_{x'}\|$ to separate labels. Require also
$$
        \inf_{\lambda_x\ge0,\ \sum\lambda_x=1}
                  \Big\|\sum_x\lambda_x y_x\Big\|^2=0,              \tag{1}
$$
with finite sums. This rules out a fixed component of the centered first vectors. It follows from a simple occupied eigenline by averaging any orbit, irrespective of the sign of the Hamiltonian. See [PAIRS](PAIRS.md#1-from-undated-static-pairs-to-a-ground-clock).

**Second check.** In this metric require path connectivity, absence of three arcs branching from a common endpoint and transitivity of the group of bijections preserving all the supplied data, fixing $*$. By [INTRINSIC](INTRINSIC.md#1-the-criterion), these conditions give exactly a continuous onto coordinate $f:\mathbb R\to X$ with all simultaneous shifts preserving the data. The translations are precisely the squares of these symmetries. The arbitrary choices are origin, scale, orientation and representative of a periodic date. This step includes injective nonclosed orbits with arbitrarily close returns.

Write $v_t=v_{f(t)}$, $v=v_0$, $y=y_0$, $m=p(1-p)$. The real shifts $R_s$ on $K$ fix $g$ and send $v_t$ to $v_{s+t}$. They are well-defined orthogonal maps by Gram equality and continuous by evaluating on a finite basis. They form a group. Its fixed space is $\mathbb Rg$ by (1). A finite-dimensional continuous orthogonal one-parameter group splits, in this cyclic representation, as
$$
 K=\mathbb Rg\oplus\bigoplus_{k=1}^n V_k,\qquad
 R_t|_{V_k}=\cos(\omega_k t) I-\sin(\omega_k t)J_k,\qquad
 m_k^{\rm vis}=\|y_k\|^2>0 .                                    \tag{2}
$$
Each $V_k$ is a real plane, $J_k^*=-J_k$, $J_k^2=-I$, and $y_k$ is the projection of $y$ onto the plane. The $\omega_k>0$ are distinct and $\sum m_k^{\rm vis}=m$. Indeed simultaneous diagonalization of the complexified shifts gives continuous characters, hence exponentials. There is at most one complex line per nonzero frequency since the translates of one vector span the moving part. Opposite characters pair into real planes. All frequencies and weights in (2) thus come from the pair data. Below write $w_k=m_k^{\rm vis}$.

## 2. The complete degree-three test

Choose a real orthonormal basis of $K$. Use the following unknowns.

* A number $s_k\in[-1,1]$ on each plane. Form the real skew matrix $D$ with $Dg=0$, $D|_{V_k}=s_k J_k$, and the Hermitian matrix $G=I-iD$.
* A Hermitian matrix $T$ on the complexification of $K$. Set $A=\operatorname{Re}T$ entrywise in the real basis. Impose
$$
                   \boxed{0\preceq T\preceq G,\qquad Tg=Gv .}      \tag{3}
$$
The identity acts by $G$ in this Gram notation. Require the linear equations
$$
 m_3(z)=z_*\|v_z\|^2+
      \sum_{x=f(t)} z_x (v_z,R_t A R_t^* v_z),
 \qquad v_z=z_*g+\sum_x z_xv_x .                                \tag{4}
$$
Use any representative date for each label. The test is independent of these choices since the periods of $f$ act trivially on $K$.

**Theorem.** After the two preliminary checks, (3)–(4) are necessary and sufficient. The centered spectral mass at $(+\omega_k,-\omega_k)$ runs through exactly
$$
                  \frac{w_k}{2}(1+s_k,\ 1-s_k)                   \tag{5}
$$
as the feasible point varies. In particular a ground account exists just when $s_k=1$ for every $k$ is feasible. The smallest possible fraction on the less populated side is
$$
           \boxed{\frac12-\frac{1}{2m}\max_{(3),(4)}
                                   \sum_k w_k s_k .}            \tag{6}
$$
Use (6) only for a nonempty feasible set. It is compact, and complex conjugation sends $D$ to $-D$ and $T$ to $\overline T$, so the maximum already accounts for either orientation. A one-sided law seen by this vector admits an entirely one-sided realization, including the unobserved levels.

The unknowns are finite. The full input is an exact function on a potentially infinite label space. Equation (4) means membership in the finite-dimensional span of its displayed coefficient functions, with equality on the full input. Given a symbolic finite Fourier tensor this amounts to matching coefficients. With raw access to a continuum one must also check that there is no residual outside that span. No fixed finite number of sampled values can verify such a claim for an unrestricted input.

### Necessity

In a realization, identify $K$ by the real Gram isometry. The matrix of complex inner products of its real basis has real part $I$ and imaginary part $-D$, where $D$ is the real compression of multiplication by $i$. For example $\operatorname{Im}\langle x,y\rangle=-(x,iy)$. This skew contraction commutes with every $R_t$ and kills $g$, since $(ig,v_x)=0$. On the distinct planes it must have the indicated form. The matrix $T_{ij}=\langle e_i,P e_j\rangle$ lies between zero and $G$, and $Pg=v$ fixes its ground column. Inserting $Q_z$ between two copies of $Q_zg$ proves (4).

For a quick sign check, the centered autocorrelation of one plane is
$$
  \langle y_k,R_t y_k\rangle
       =w_k(\cos\omega_kt-i s_k\sin\omega_kt).
$$
Fourier uniqueness gives (5), even for a competing Hilbert space with additional continuum spectrum.

### Sufficiency and a size bound

Use the complex vector space of formal columns in the chosen basis with Gram matrix $G$, quotienting by its null space. The real columns are still isometrically embedded as real vectors, since $x^\top D x=0$. The complex dimension is $r=\operatorname{rank}G$. The rotations preserve $G$ and descend to unitaries. The zero eigenspace consists only of the ground line. On each plane the two possible masses are (5).

By (3) the form $T$ descends as well, giving a positive contraction $C$ with $Cg=v$. Since $\langle g,Cg\rangle=\|v\|^2=p$, positivity implies $(C-C^2)g=0$. Write $B=(C-C^2)^{1/2}$ and append a copy of its range. On the enlarged space take the projection
$$
            \begin{pmatrix} C&B\\ B&I-C\end{pmatrix},             \tag{7}
$$
with the second row or column restricted to that range. It squares to itself by commutation and sends $g$ to $v$. Give the added space any nonzero positive frequency, a positive harmonic when there is a period. This preserves every required period, the simple occupied line and any requested ground condition. The operator in (7) and its translates reproduce the data by (4). Thus at most $2r$ complex dimensions suffice. The two extreme sign choices on each plane reduce its complex rank to one. Intermediate choices use two.

For this particular feasible point, the size $r+\operatorname{rank}(C-C^2)$ is minimal. In any dilation the omitted block from the visible columns has squared Gram operator $C-C^2$. Formula (7) meets that dimension bound. This is ordinary projection dilation applied after identifying the correct complex Gram matrix.

**Useful simplification.** If the question is existence with no restriction on energy signs, replace (3) by $0\le A\le I$ over the reals and $Ag=v$. Necessity is immediate on real columns. Sufficiency follows by choosing $D=0,T=A$. A symmetric assignment of signs is always possible at degree three unless a further physical restriction has been imposed. For example, the data alone at this order cannot force all models to have a ground preparation, even if a ground account is compatible.


## 3. When the real compression is determined

There is no gap restriction in (3)–(6). For the subsequent stronger conclusions one needs $A$ to be uniquely determined. This is itself testable, for instance by bounding each entry over the real feasible set. The following simple sufficient condition permits repeated gaps between excited levels. With $E=\{\omega_k\}$ require
$$
                          (E+E)\cap E=\varnothing.                \tag{8}
$$

**Proof.** Suppose two real matrices fit. Their difference $N$ kills $g$. Its translates $N_t$ therefore only have frequencies $0$ and $\pm\omega_i\pm\omega_j$. Any list $l$ including a possible skip with $v_l=0$ gives $\sum l_{f(t)} N_t=0$. Indeed compare (4) on $z+l$ and $z$. The quadratic form of this sum vanishes on every $v_z$, hence everywhere. Consequently $v_t\mapsto N_t,\ g\mapsto0$ extends linearly from $K$. The frequencies of $N_t$ must therefore belong to $\pm E$. Under (8) the two lists are disjoint. This proves uniqueness. It supplies a constructive inverse too. For every such $l$, the difference $m_3(z+l)-m_3(z)$ recovers a quadratic form on $K$ by polarization. Solving the finite linear equations or separating the two frequency lists recovers $A$.

### A direct ground test after this step

Join to $K$ a real unit $w$ perpendicular to it and define an orthogonal complex structure $J$ by $Jg=w,\ Jw=-g,\ J|_{V_k}=J_k$. The translated first vectors then have positive energies in this convention. Let
$$
        b_+=Jy,\qquad C_+=\begin{pmatrix}A&b_+\\ b_+^\top&p\end{pmatrix}
                                 \quad\text{on }K\oplus\mathbb Rw .
$$
For a feasible real $A$, a ground clock with this compression exists **if and only if** $C_+J=JC_+$. This can replace an optimization at the endpoint of (6).

Indeed the complex span of the first vectors in a ground realization has precisely this underlying real space by (5). On it a complex-linear compression must send $w=ig$ to $iv=b_++pw$. Conversely commutation makes $C_+$ complex linear. It is a positive contraction. Rotate any vector by a complex scalar of unit modulus until its coefficient along $w$ vanishes. Its quadratic form and norm are unchanged. On $K$ the required inequalities follow from $0\le A\le I$. Apply (7) to this contraction. If its square equals itself there is no leakage. Then **every** ground realization with this $A$ has identical ordered amplitudes at all lengths, after aligning dates and the simultaneous conjugation convention. This follows because the complex span of the first vectors reduces both the projection and the time group. The same check yields the unique reachable generator. The Hamiltonian on unused dimensions remains unrestricted.

These statements have an important special case. For a fully visible ground reference with (8) the first three static moments suffice for all ground predictions without requiring the fourth or a bound on the competitor's dimension. Higher moments still matter for comparison with arbitrary stationary preparations or with devices without a time group. See [HIDDEN-LINE](HIDDEN-LINE.md) and [ERASED](ERASED.md). With resonances, [CYCLES](CYCLES.md) gives a different sufficient condition and [FIFTH](FIFTH.md) gives a limitation.

## 4. How this relates to earlier results

* The transformation between moments of linear combinations and symmetric tensors is classical. For the quantum setting see [Schwonnek and Werner](https://arxiv.org/abs/1802.08342). Classical polarizations, the positive-kernel construction, Fourier decomposition of a unitary group, and (7) are ingredients of the argument. [PAIRS](PAIRS.md) treats a known ground with pair information alone, including infinite-dimensional visible spaces.
* [Budroni, Moroder, Kleinmann and Gühne](https://arxiv.org/abs/1302.6223) use positive moment matrices and projective identities to bound temporal correlations. [Sohbi and collaborators](https://arxiv.org/abs/2102.04608) study dimension certification for sequential projective data. [Manos, Weilenmann and Navascués](https://arxiv.org/abs/2507.06912) constrain the energy distribution in a different timed experiment with a final demolition measurement and obtain feasibility, certification and extrapolation results. In that setting the prepared state itself can evolve and the measurement times are given. [The Euclidean two-point bootstrap](https://arxiv.org/abs/2511.08560) uses reflection positivity and equations of motion with thermal or ground conditions.
* [Thermal Wightman spectral representations](https://arxiv.org/abs/1810.03118) address multi-time correlators with a thermal relation among orderings. Here neither that relation nor the ordered correlators are supplied. The same projection both prepares the first vector and occurs again in the cubic data. This is the role of the ground column in (3). The measured input to (4) is fully symmetric.
* The candidate results are the combination of an intrinsic time test with (3)–(6), the exact attainable opposite-side cost, and the additional identification theorem at degree four. They are conditional on the chosen stationary model. The prior literature establishes many component methods and stronger results for some other inputs. This search cannot settle priority by absence of a match.


## 5. Verification and further questions

The matrix characterization and frequency-support argument above are written proofs. [This reproduction script](verification/hidden_line.py) checks the matrix inequalities, their physical realizations and the cubic and quartic identities on a family with a rank-one defect. The general matrix test is not asserted to be formalized. [INTRINSIC](INTRINSIC.md) and [HIDDEN-LINE](HIDDEN-LINE.md#8-verification-extensions-and-limits-of-the-conclusion) give the associated Lean coverage for the time coordinate and the fourth-order sign theorem. For recovery of several successive hidden energies see [HARMONICS](HARMONICS.md).

