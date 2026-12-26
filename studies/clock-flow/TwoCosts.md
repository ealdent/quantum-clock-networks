# Recovering laboratories from two unordered energy terms

[Study 26](README.md) · [Which changes are allowed?](LocalChoice.md) · [One common eigenvector](OneRay.md) · [What the stationary pair cannot do](StaticChoice.md)

**There is a finite stationary model in which two static terms identify individual qubits and their entire local operator algebras.** One term alone and a state stationary for it cannot do this. The extra physical premise is that the separate contributions to energy have meaning. The reconstruction uses a particular test for what counts as a site. It needs neither a chosen tensor split nor the ability to turn a coupling on and off.

## The law

Take the unordered pair of positive operators $\{K,Y\}$ on an $N$-dimensional space, $N\ge2$. The model class is specified up to simultaneous unitary conjugation by
$$
K=\operatorname{diag}(0,1,\ldots,N-1),\qquad
P=|f\rangle\langle f|,\quad f_j=N^{-1/2},\qquad
Y=NI-K+P .
$$
The cost unit is fixed. $K$ is singular and $Y\ge I$. Thus the data themselves distinguish the two terms. The sum $H=NI+P$ determines $P$ and the ground projector $I-P$. The stationary density $\rho=(I-P)/(N-1)$ contains no information about $K$ beyond the sum. If one prefers a zero-energy constraint, subtract the constant $NI$ from the total.

Every nonzero vector orthogonal to $f$ is a ground vector. None is an eigenvector of $K$, since each nondegenerate eigenvector has a nonzero component along $f$. More generally any matrix commuting with both costs is scalar. It has to be diagonal in the $K$ basis and all its diagonal entries must coincide by commutation with $P$. Thus [the obstruction for a shared ray](OneRay.md) does not apply. The individual terms move vectors out of the ground space. They are static data, with no permission to apply them to the state.

## A coordinate-independent test

Look for **all** Hermitian operators $X$ and real $w>0$ satisfying
$$
 XP=P,\qquad [K,[K,X]]=w^2X.
$$
The first test fixes the distinguished vector. The second asks for matrix entries across a single absolute cost difference. The double commutator is just a polynomial in matrices. In particular we do not assume $X^2=I$, a dynamical response, or a list of values for $w$.

**Exact answer for every $N$.** A solution exists exactly when $w$ is a positive integer $d$ with $2d\mid N$. For that $d$ it is unique. Divide the levels into consecutive blocks of $2d$ levels. Exchange the two halves of every block. The resulting permutation matrix is $X_d$.

Here is why. In cost coordinates a nonzero $X_{ij}$ needs $(i-j)^2=w^2$. Every row sums to one by $XP=P$. Thus $w$ is a positive integer. Write $u_j=X_{j,j+d}$, extended by zero when the second index is out of range. For $0\le j<N$ Hermiticity and the row sums give
$$
 u_j+\begin{cases}\overline{u_{j-d}}&j\ge d\\0&j<d\end{cases}=1.
$$
Consequently $u_j=1$ when $j\bmod 2d<d$ and $0$ otherwise. Any incomplete last block leaves a required entry beyond the last level. Conversely, complete blocks give a Hermitian permutation satisfying both equations. This recurrence proves a matrix identity. Its index is a cost label.

## From solutions to subsystems

When $N=2^n$, the complete list is $d=2^k$ with $0\le k<n$. Representing level indices in binary is now a way to check the answer. $X_d$ flips precisely bit $k$. The intrinsic observable
$$
 Z_d=(X_d K X_d-K)/d
$$
is $+1$ on the zero bit and $-1$ on the one bit. Write $D_d(a,b)=((a+b)I+(a-b)Z_d)/2$. For **every** two-by-two matrix $M$ the expression
$$
 D_d(M_{00},M_{11})+D_d(M_{01},M_{10}) X_d
$$
acts by $M$ on this bit and by identity on all the others. The ranges commute for distinct gaps and products of their matrix units give all matrix units. This proves a concrete simultaneous tensor structure without individually naming the factors in the input. A change of coordinates conjugates the answers.

For $N=6$ the two solutions have gaps 1 and 3. Flipping by 3 changes the parity distinguished by $Z_1$. The two solutions do not define independent sites. For odd $N$ there are no solutions. The test makes a specific, restrictive choice about the kind of subsystem sought.

## What was added?

The privileged line here is the **excited** line of the total energy. Its equal overlaps with the eigenvectors of one term supply information missing from the stationary pair. This connects to [Soulas, Franzmann and Di Biagio, Theorem 3.9 and Eq. (18)](https://arxiv.org/pdf/2512.07468v2#page=12), where a simple spectrum and a full-support vector allow a unitary-invariant property selecting a tensor structure. Here the line comes from the sum and the test has an explicit solution. [Observable-induced tensor products](https://arxiv.org/pdf/quant-ph/0308043v1#page=1) clarify why the resulting algebras suffice for a split. The additional physical question is which elements anyone can actually use.

The model is deliberately special. The separate costs, their spectra, their relative position and the choice of test do real work. If $V$ fixes the line $P$, then changing the terms to $VKV^\dagger,VYV^\dagger$ preserves the sum and the stationary density exactly, and carries every recovered algebra to its conjugate. The pair $(H,\rho)$ still cannot pick a representative. Uniqueness here refers to all solutions of the stated equations for the supplied terms. Other criteria for locality are possible.

## Proof boundary

* [CostGround](formal/CostGround.lean) and [CostIntrinsic](formal/CostIntrinsic.lean) prove positivity, stationarity, recognition of the singular term, the joint commutant and covariance under complex star-algebra equivalences.
* [CostMode](formal/CostMode.lean), [CostRows](formal/CostRows.lean), [CostBlocks](formal/CostBlocks.lean) and [CostSolution](formal/CostSolution.lean) prove the equivalence for arbitrary real gap, with both directions and no prior factorization.
* [CostBits](formal/CostBits.lean) and [CostLocal](formal/CostLocal.lean) identify the simultaneous bit coordinates and all two-by-two operators by their full matrix entries. Generation by products of matrix units is the written consequence above.
* [cost_labs.py](checks/cost_labs.py) solves the Hermitian linear equations independently for 276 gaps across dimensions 2 through 24 after random changes of basis. It also checks the failure of mutual locality in dimension 6. No finite calculation establishes that these costs describe our universe.
