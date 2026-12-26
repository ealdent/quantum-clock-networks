# Can the state itself contain an oriented clock?

[Study 26](README.md) · [Finite state tests](Spin.md) · [Noise and dimension](WeakTests.md) · [Choosing the rate](Calibration.md)

Suppose an observer has no Hamiltonian, graph, clock face, or list of gates. The observer knows the joint fluctuations and mean commutators of a collection of observables in one state. Can a sequence with a distinguished direction be **forced** by this information?

There is an exact yes for a specific meaning of a sequence. A one-sided response to a family of static tests forces a two-sided chain of orthogonal vectors inside the original fluctuation space. Even the position of a cut in that chain can be recovered. There is also a serious obstruction. **If adjacent readings commute, the sequence has period at most two.** In particular it cannot be the infinite chain.

The chain is a set of distinguishable *directions of fluctuations*. Turning that into a clock whose mutually exclusive positions are physical events needs a further argument. A stationary mixture of two-level systems gives a sharp counterexample to a stronger reading of the test.

## 1. The data and the chosen test

Take centered self-adjoint probes, with real linear combinations allowed. For a positive normalized state $\omega$ form

$$
g(x,y)=\tfrac12\omega(xy+yx),\qquad
c(x,y)=\tfrac1{2i}\omega(xy-yx).
$$

Pass to the quotient by zero variance and complete for $g$. The state Cauchy–Schwarz inequality gives $|c(x,y)|\le\|x\|\|y\|$. Consequently $c(x,y)=\langle x,Ry\rangle$ for a unique real skew-adjoint contraction $R$. We use the positive square root

$$
C=(I+R^2)^{1/2},\qquad T=C-R,\qquad U=-T^2.
$$

$C$ commutes with $R$, and $(C+R)(C-R)=(C-R)(C+R)=I$. So $T$ and $U$ are orthogonal. In a plane where $R$ multiplies by $-i\sin d$, $-\pi/2\le d\le\pi/2$, $T$ multiplies by $e^{id}$ and $U$ by $-e^{2id}$.

**What is chosen?** The skew form, its orientation convention, and the allowed space of probes enter the test. The square root is canonical for that form. The formula $U=-T^2$ is one specific calibration. Its merit here is that the two complementary parts of the state give a particularly simple exact analysis. Other calibrations matter. [Calibration](Calibration.md) tests which ones survive composition with independent systems.

For unit vectors $a,b$, define static numbers
$$
s_n=c(b,U^n a),\qquad n\in\mathbb Z.
$$
The state and the named probes stay fixed. Negative powers denote inverse filters. The index is a power in a calculation. We have yet to supply a means of implementing filtered probes or to establish any temporal meaning. For a finite list these values can be computed from two-point data. If $x$ is an available binary observable, the change of the mean of $y$ after conjugating it by $\exp(i\theta x)$ has derivative $-2c(x,y)$ at zero. This motivates the word *response*. Such a conjugation experiment takes additional physical resources.

The **one-sided test** is
$$
s_n=0\quad(n\ge0),\qquad s_{-1}\ne0.
$$
It distinguishes an asymmetric pair of spectral correlations. It does not test every physical state, every operation, or every way of reading either system. One can change the sign of $b$ so $s_{-1}>0$.

## 2. What the response forces

For this test on the completed space the following three properties are equivalent.

1. Some pair has a one-sided response.
2. There is a unit $e$ for which $e_j=U^je$, $j\in\mathbb Z$, is an orthonormal family.
3. Some pair of unit vectors passes the test with $s_{-1}=1/2$.

For **every** pair with silent returns the sharp bound is
$$
|s_{-1}|\le \|a\|\|b\|/2 .
$$

Here is the reconstruction for the *given* pair. Write $b_*=UTb$. The factorization $2TR=I+U$ gives
$$
2s_n=\langle b_*,U^{n+1}(I+U)a\rangle .
$$
Let $M=\overline{\operatorname{span}}\{U^ja:j>0\}$, $f=a-P_M a$. The only possible projection of $b_*$ on $M$ is an alternating mode. In fact $v=P_M b_*$ obeys
$\langle v,v+Uv\rangle=0$ by silence and forward invariance of $M$. Equal norms give $Uv=-v$. Therefore
$$
2s_{-1}=\langle b_*,(I+U)a\rangle
=\langle b_*-v,a\rangle=\langle b_*,f\rangle .
$$
This proves the bound and forces $f\ne0$ when the signal is nonzero. $U^jf\in M$ for every $j>0$, so $e=f/\|f\|$ has mutually orthogonal translates. Conversely take $a=e$, $b=(UT)^{-1}e$. This gives precisely the one-sided test at $1/2$. There is no requirement that the reconstructed vectors be bounded operators in the original algebra.

On the closed span of the $e_j$, the subspaces $M_k=\overline{\operatorname{span}}\{e_j:j\ge k\}$ satisfy
$$
U M_k=M_{k+1}\subsetneq M_k,\qquad M_k\ominus M_{k+1}=\mathbb R e_k.
$$
Thus the differences of their projections give a sharp discrete position observable on **this Hilbert space**. The basis is obtained from $a$ and $U$ alone. The witness $b$ certifies that the construction cannot collapse. There may be arbitrary other sectors. A second source can select a different sector or cut.

The argument is the wandering-vector mechanism of the Wold decomposition. For mathematical background see [Trivedi and Veerabathiran’s introduction to the isometry decomposition](https://arxiv.org/pdf/1904.05122#page=1) and [Bingham on prediction](https://arxiv.org/abs/2111.08560). We do not claim that the shift construction or the relation of the skew form to modular theory is new.

**Near equality with exact silence.** For $\|a\|,\|b\|\le1$ let $m=2s_{-1}>0$. The two overlaps with $e$ multiply to $m$ since they equal $\|f\|$ and $m/\|f\|$. Thus for every $j$,
$$
\|U^ja-e_j\|^2+\|U^jb_*-e_j\|^2\le4(1-\sqrt m).
$$
At equality in the signal bound the original source and the rephased detector coincide with $e$. Complexifying this sector sends $e_j$ to $z^j$ in $L^2$ of the unit circle with normalized angular measure. In particular a fixed finite system or a spectral gap anywhere around that circle precludes the exact test. No norm limit in time or external clock has entered this proof.


## 3. An obstacle to jointly readable records

For real $x$ set $p(x)=-c(x,Ux)$. Direct expansion gives
$$
U-U^{-1}=4CR,\qquad
p(x)=2\langle Rx,C Rx\rangle\ge0.
$$
In particular
$$
\begin{aligned}
s_{-1}-s_1 &=4\langle Rb,C Ra\rangle,\\
|s_{-1}-s_1|^2&\le4p(a)p(b),\\
\|U^2x-x\|^2&\le8p(x).
\end{aligned}
$$
The second line is Cauchy–Schwarz for a positive form. The third follows from $C^2\le C$, or by adding the nonnegative forms of $C$ on $(I-C)Rx$ and $R^2x$. In particular, **even a single contrast $s_{-1}\ne s_1$ forces a nonzero mean commutator between adjacent versions of each probe.** If $x,Ux$ are represented by commuting observables then $p(x)=0$ and the entire sequence repeats after two steps. The same is true if their mean commutator happens to vanish. This is a finite test and does not require saturation.

There is a simple operational error bar. Suppose $x$ and $Ux$ have norms at most one and can be approximated by two commuting centered records of norm at most one, each within $\eta$ in the fluctuation norm, including any enlargement in which the original two-point data are preserved. Bilinearity and contraction give $p(x)\le 2\eta$. If this works for both ports, $\eta\ge |s_{-1}-s_1|/4$. A more elaborate encoding, a change of state or a measurement that only preserves classical statistics is a different task.

The obstruction is stronger at the exact maximum. In the distinguished plane representation $U=-e^{2id}$, $R=-i\sin d$, and $d$ is uniform on $[-\pi/2,\pi/2]$ by orthogonality. For any positive integer $k$,
$$
c(a,U^ka)=\frac{(-1)^k}{\pi}\int_{-\pi/2}^{\pi/2}\sin d\,\sin(2kd)\,dd
=-\frac1\pi\left(\frac1{2k-1}+\frac1{2k+1}\right).
$$
The symmetrized overlaps vanish for distinct labels, yet the quantum imaginary part at lag one has magnitude $4/(3\pi)$. Even the complex vectors obtained by applying these probes to a purification are not mutually orthogonal. A general theorem that confuses these two inner products would make an incorrect record prediction.

## 4. The strongest average signal in a static mixture

Use a classical label $d$ uniform on $(-\pi/2,\pi/2)$. In each block put one qubit in the state and consider the observables
$$
\rho_d=\tfrac12\operatorname{diag}(1+\sin d,1-\sin d),\qquad
X(z)=\begin{pmatrix}0&\bar z\\z&0\end{pmatrix}.
$$
The product trace has real part $\Re(\bar x y)$ and imaginary part $\sin d\,\Im(\bar x y)$. Thus in the off-diagonal planes $R$ and $U$ are exactly as above. These planes are orthogonal to the diagonal ones for both forms. Take
$$
a(d)=X(1),\qquad b(d)=X(-e^{-3id}).
$$
The tuned detector equals the source. Every filtered probe in this example is binary, with square $I$. All the nonnegative responses vanish and $s_{-1}=1/2$. Almost every qubit block is full rank.

Here is a different experiment on the same state. Read the classical label too. The return at zero inside a block is
$$
s_0(d)=\tfrac12(\cos 4d-\cos 2d).
$$
It has mean zero, root mean square $1/2$, and mean absolute value $3\sqrt3/(4\pi)$. The directional cancellation disappears on refining the observation. In *any* such mixture let $s_n(d)$ denote the block return. Within a plane $U+U^{-1}=(4\sin^2d-2)I$, hence
$$
|s_{-1}+s_1|\le 2\,\mathbb E|s_0(d)|.
$$
This gives a check even if the phases and populations are unknown. Access to the classical block label is essential for it.

No individual qubit carries an infinite list of jointly readable positions. There is a genuine shift of fluctuation vectors across the ensemble. The same state need never traverse the labels. This defeats a proposed inference from the one-sided mean to the impossibility of a stationary explanation. It also suggests a stronger question about commutation on whole algebras, addressed in [the additive model](Modular.md).

## 5. What Lean checked

The files use the real inner product and allow a nontrivial kernel and either norm endpoint of $R$.

| Claim | Proof entry |
| --- | --- |
| Closed tail, innovation, uniqueness, two-sided orthogonal shift and converse | [OneSide](formal/OneSide.lean), [Innovation](formal/Innovation.lean), [Bilateral](formal/Bilateral.lean) |
| Both ports approach the same basis vector, nested cuts and rank-one differences | [PortAnchor](formal/PortAnchor.lean), [PortCuts](formal/PortCuts.lean) |
| $R,C$ to orthogonal filter, including the possible alternating mode | [Polar](formal/Polar.lean), [Alternating](formal/Alternating.lean) |
| Exact half bound, forced chain, attainable converse | [HalfSignal](formal/HalfSignal.lean) |
| Imbalance, compatibility, period and squared-distance test | [Adjacent](formal/Adjacent.lean), [Compatible](formal/Compatible.lean) |
| Matrix traces and recovery by resolving labels | [QubitState](formal/QubitState.lean), [BinaryMixture](formal/BinaryMixture.lean), [RefinedLabel](formal/RefinedLabel.lean) |

Lean starts the general argument at $R,C$ with the stated algebraic properties. The construction by completion and functional calculus, the passage to the spectral representation, the continuous integral example and the physical interpretation use the written arguments. [Spin](Spin.md) gives entirely finite versions. The polariser and its relation to state correlations are standard. See [Longo, §2, especially Proposition 2.4](https://arxiv.org/pdf/2111.11266#page=7). None of the arguments identifies the observation of the clock as the physical cause of a passage of time.
