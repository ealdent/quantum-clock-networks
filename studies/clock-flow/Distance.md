# Can two distant readings force a whole clock?

[Study 26](README.md) · [Hidden degrees of freedom](Hidden.md) · [Matrix checks](checks/distance.py)

Suppose the only accessible positions are two disjoint regions. You know how many local interactions must separate them, their weights in a stationary code, and the energy band outside it. **If the second weight is as large as the other data allow, every intervening layer is forced.** The layers carry the whole input, the restriction of the law is a nearest-neighbor path, and the probability of every cut is fixed. This holds on a graph with loops, arbitrary degeneracies, complex matrix entries and extra unoccupied states. No independent switches are needed.

There is a real assumption here. The static universe must attain a specific optimum. A generic static ground state need not do so. We first ask which observation could imply a history, and then whether the history had to be put in by hand. Persistent records, a direction of reading and the choice of a local algebra are separate issues.

## 1. The data

Take a finite Hermitian $H\ge0$. Let $W$ isometrically encode an input space into the **whole** ground space at zero, $P=WW^\dagger$. All positive energies lie in $[\gamma,\Lambda]$ with $0<\gamma<\Lambda$. Write

$$
T=\frac{(\Lambda+\gamma)I-2H}{\Lambda-\gamma},\quad
t=\frac{\Lambda+\gamma}{\Lambda-\gamma},\quad
q=\frac{\sqrt\Lambda-\sqrt\gamma}{\sqrt\Lambda+\sqrt\gamma}.
$$

The ground eigenvalue of $T$ is $t=(q+q^{-1})/2>1$. The excited band lies in $[-1,1]$. Let $C_j$ be the Chebyshev polynomials with $C_j(\cos\theta)=\cos(j\theta)$, $c_j=C_j(t)$. Assume orthogonal reading projections $A,B$ with

$$
B T^i A=0\quad(0\le i<d),\qquad m=d-1\ge1,\qquad \kappa=c_m=(q^m+q^{-m})/2.
$$

This is a power condition on a single matrix. It is equivalent to the same zeros for $H$. On a graph of nonzero position blocks the zeros follow from distance at least $d$. Cancellations also give zeros, so use actual graph distance for geometric conclusions. No experiment has to evolve a clock for $d$ steps.

The readings have effects $M=W^\dagger A W$, $N=W^\dagger B W$ on the input. In a clock that reveals no information about the input, these are $aI,bI$. For that case the price is

$$
\boxed{\quad ab\,\kappa^2\le (1-a)(1-b).\quad} \tag{1}
$$

The polynomial distance method has important precedents in [Chung, Faber and Manteuffel](https://epubs.siam.org/doi/10.1137/S0895480191217776), in [spectral characterizations of structure around a set](https://www.sciencedirect.com/science/article/pii/S0024379599001548) and in [Bausch and Crosson on history Hamiltonians](https://arxiv.org/abs/1609.08571). The continuum analogue of (1) is a theorem of [Friedman and Tillich](https://www.cs.ubc.ca/~jf/pubs/web_stuff/distance.pdf). We use this line of mathematics for the inverse problem below. No priority claim is intended.

## 2. The operator bound is an exact feasible region

The effect $M$ need not be a scalar, invertible or even commute with $N$. Set
$$
D=I+(\kappa^2-1)M,\quad V=\kappa D^{-1},\quad F=(I-M)D^{-1}.
$$
Then
$$
\boxed{\quad 0\le N\le F.\quad} \tag{2}
$$

In fact, put $J=AWV$, $R=W-C_m(T)J-BW$. The complete discrepancy is

$$
F-N=R^\dagger R+J^\dagger (I-P)(I-C_m(T)^2)(I-P)J. \tag{3}
$$

Both terms are positive. To check the identity, apply $B$ to $W-C_m(T)J$. Only $BW$ survives, by separation. Apply $P$ instead and get $WF$. Finally $J^\dagger(I-P)J=V(M-M^2)V=F-F^2$. Pythagoras gives (3).

[The spectral calculus](formal/SpectralCut.lean) and [the operator identity](formal/OperatorPrice.lean) verify this argument on vectors, with spectral coordinates and Parseval explicit. The proof uses $Wv$ and $AWv$ and tests the input $Dv$. Invertibility of $D$ follows from $D\ge I$.

**One scalar effect is enough for an equality test.** If $M=aI$ and the average of the last reading on the maximally mixed input reaches $(1-a)/(1-a+\kappa^2 a)$, (2) forces $N$ to be that scalar on every input. If only both averages are known this inference fails. Mix optimal lines with different left weights. The function $a\mapsto(1-a)/(1-a+\kappa^2 a)$ is strictly convex, so the mean of the right weights exceeds its value at the mean left weight. Average data cannot then be interpreted as an input-independent clock.

Conversely every pair of effects in (2) occurs, if additional states are allowed. Diagonalize $M$. Give each eigenvector its own optimal path from §5, using a stationary mode on the right alone for $a=0$ or on the left alone for $a=1$. At the last shell this realizes the map $\sqrt F$ into a copy of the input space, padding missing directions by dark states. On the support of $F$ set $K=F^{-1/2}NF^{-1/2}$, extended by zero. It is a positive contraction. Adjoin another copy in the excited band and take $B$ on these two copies to be the projection onto the range of $u\mapsto(\sqrt K u,\sqrt{I-K}u)$. Compression gives $N$ and separation is unchanged. Endpoints with eigenvalues 0 or 1 can have zero overlap with one region. The nontrivial reconstruction uses $0<a<1$.

## 3. Every cut, including imperfect clocks

Split $m=k+l$. A cut $U$ is an orthogonal projection that contains the supports of $T^i A$ for $0\le i\le k$ and kills those of $T^j B$ for $0\le j\le l$. These spaces are orthogonal by separation. On a graph, take the closed radius-$k$ ball from $A$, or the complement of the closed radius-$l$ ball from $B$. Define

$$
D_k=c_k MV+c_l F,\quad
E_k=C_k(T)J+C_l(T)BW-WD_k,\quad G=F-N.
$$

The two terms on the left of $WD_k$ live on opposite sides of every such cut. The sharp feature of the argument is **no summation of errors over the layers**. One has

$$
\begin{aligned}
\big(c_k MV-W^\dagger U W D_k\big)^\dagger
\big(c_k MV-W^\dagger U W D_k\big)
&\le E_k^\dagger E_k\\
&\le G+(c_l^2-1)G^2\le c_l^2 G. \tag{4}
\end{aligned}
$$

For the first inequality compress $UE_k$. For the second use $W^\dagger R=G$. The ground component of $E_k$ is $-c_l WG$. In each excited fiber $x=\cos\theta$ its expression is
$$
\sin(l\theta)\sin(m\theta)J_x-\cos(l\theta)R_x,
$$
since $k=m-l$. This is one coordinate of an orthogonal rotation of the two vectors appearing in (3). Squaring and summing gives (4). Finally $0\le G\le I$.

For $M=aI$ put $D=1+(\kappa^2-1)a$, $b_*=(1-a)/D$. For every unit input $u$,

$$
\left\|\left(W^\dagger U W-
\frac{a\kappa c_k}{a\kappa c_k+(1-a)c_l}I\right)u\right\|
\le \frac{c_l D}{a\kappa c_k+(1-a)c_l}\sqrt{b_*-\|BWu\|^2}. \tag{5}
$$

This estimate also holds on a single eigenvector of $M$ with eigenvalue $a$. The denominator is positive. The constant depends on geometry and the energy ratio, and can be large for long paths at fixed gap. [CutError](formal/CutError.lean), [CutLaw](formal/CutLaw.lean) and [Profile](formal/Profile.lean) prove the rotation, both error bounds and (5).

**Square-root error is necessary in general.** Take $d=3,t=2,a=1/2$. In the construction in §5 change the three normalized excited masses of the left endpoint from $(3,3,1)/7$ to $(3+u,3-2u,1+u)/7$ for $0<u\le1/2$. Apply the same orthogonalization. The right endpoint is the unit vector orthogonal to the first three powers, so the excited coordinate products with the left endpoint are the negative interpolation coefficients times their ground coordinate product. Normalizing gives
$$
b^{-1}=1+\frac{63}{3+u}+\frac{63}{3-2u}+\frac7{1+u}.
$$
The first two orthonormal vectors are the left vector $L$ and $(T-\langle L,TL\rangle)L$ divided by its norm. Their total ground weight is $1/2+18/(48+7u)$. Thus $0<1/50-b\le u^2/50$ while the first interior cut misses $7/8$ by at least $u/20$. [SquareRoot](formal/SquareRoot.lean) verifies the two bounds and rules out a linear modulus. This example keeps the gap, ceiling, distance and left weight fixed.


## 4. What exists at equality?

Assume $M=aI$ with $0<a<1$ and $N=b_* I$. Write $L_k$ for the radius-$k$ ball projection from $A$, $L_{-1}=0$, and $L_d=I$. Put $P_k=L_k-L_{k-1}$. Equation (5) fixes every cumulative weight:
$$
W^\dagger L_k W=F_k I,\qquad
F_k=\frac{a\kappa c_k}{a\kappa c_k+(1-a)c_{m-k}}\quad (0\le k\le m).
$$
Use $F_{-1}=0,F_d=1$. We have $F_0=a$, $F_m=1-b_*$. The $c_j$ are strictly increasing, so $p_k=F_k-F_{k-1}>0$ at **every** layer. Using the other extremal cut in §3 gives exactly the same result. The difference of those two cuts is positive and annihilates $W$. Hence $P_kW$ is supported at distances exactly $k$ and $d-k$ from the two ends. In particular every position seen by the code lies on a shortest path. The graph may have many such paths.

Define $Y_k=P_k W/\sqrt{p_k}$. The $Y_k$ are isometries with orthogonal ranges, and $W=\sum_k\sqrt{p_k}Y_k$. Thus reading any layer recovers every unknown input up to an isometric encoding. Let $D_k$ now denote the scalar in §3. Equality in (4) gives the stronger vector identities
$$
D_k L_k W=C_k(T)AW\,\kappa/D,\qquad
D_k(I-L_k)W=C_{m-k}(T)BW. \tag{6}
$$
They show that the span of the layer encodings is exactly the span of the first $m+1$ powers on $AW$, together with $W$. It is invariant. In fact $T$ sends the first $m$ powers into that span. To handle the last one, use $L_mW=W-BW$, $TW=tW$ and $TBW=D_{m-1}(I-L_{m-1})W$. The recurrences in (6) have scalar coefficients, so the action there is a scalar matrix tensored with identity on the payload. Locality makes it tridiagonal. Every successive coupling is nonzero, since otherwise the powers from the first layer could never span through the break. Hermiticity makes the complement invariant too. Scaling back gives a weighted history Hamiltonian. Extra modes can remain completely outside the reconstructed subspace.

If $M$ is nonscalar and $N=F$, the two commute. The same argument on each eigenspace in $(0,1)$ applies with its own weights. The compression of each cut is a function of $M$ by (4) since $D_k$ is invertible. Distinct eigenspaces therefore have orthogonal layer encodings.

**What does this say about time?** The data force a chain of reversible identifications $Y_jY_i^\dagger$ between the occupied layer spaces. In a given physical factorization these can be noncommuting gates, records or just identity. Arbitrary rotations of the payload in each layer preserve the two probabilities and the spectrum. Without independent local observables one cannot read specific dynamics out of these invariants. Exchanging the two ends reverses the account.

## 5. Why the price can actually be attained

There is an independent spectral derivation that also constructs all the required scalar paths. For a unit input $u$ let $f_j,g_j$ be the projections of $AWu,BWu$ onto the excited eigenspace at $x_j$, divided by $\sqrt{a(1-a)}$ and $\sqrt{b(1-b)}$ respectively. Each family has sum of squared norms one. Separation gives
$$
\sum_j x_j^k\operatorname{Re}\langle f_j,g_j\rangle=-\alpha t^k,\qquad
0\le k\le m,\qquad \alpha=\sqrt{ab/((1-a)(1-b))}.
$$
Using $C_m$ gives the second exact identity
$$
\sum_j\Big(\|g_j+C_m(x_j)f_j\|^2+
(1-C_m(x_j)^2)\|f_j\|^2\Big)=2(1-\alpha\kappa).
$$
Every summand is nonnegative. At equality all the occupied excited energies must correspond to the extrema $x_j=\cos(j\pi/m)$, $0\le j\le m$, with $g_j=-(-1)^j f_j$. If $L_j(z)=\prod_{i\ne j}(z-x_i)/(x_j-x_i)$ then applying $L_j$ to the moment relation gives
$$
\pi_j=\|f_j\|^2=(-1)^j L_j(t)/\kappa>0.
$$
All extrema occur since the numerator factors are positive and exactly $j$ denominator factors are negative. The masses sum to one by interpolation of $C_m$. This pins the entire spectrum visible to the endpoint. For a code, polarization on inputs makes each normalized component an isometry independent of the chosen vector.

**Construction.** On $d+1$ spectral coordinates set $T=\operatorname{diag}(t,x_0,\ldots,x_m)$ and choose unit vectors
$$
L=(\sqrt a,\sqrt{1-a}\sqrt{\pi_j}),\qquad
R=(\sqrt{b_*},-\sqrt{1-b_*}(-1)^j\sqrt{\pi_j}).
$$
The mixed moment $\langle T^k L,R\rangle$ vanishes for $0\le k\le m$ by interpolation. The next moment is nonzero, since the monic polynomial $\prod_j(X-x_j)$ kills all excited coordinates and has a nonzero ground product. Orthogonalize $L,TL,\ldots,T^dL$ in order. They are independent by pairing with $T^{d-i}R$, giving a triangular matrix with nonzero diagonal. The first and last normalized stages are $L$ and $\pm R$. Symmetry and the power filtration give a tridiagonal matrix with nonzero adjacent entries. Choose local signs so ground amplitudes are positive. Undo the affine transformation of $T$ to get a positive law with the specified gap and ceiling. Tensor with the payload and choose any local unitary frames. Thus the feasible region in §2 is exact.

[Chebyshev](formal/Chebyshev.lean), [Moments](formal/Moments.lean), [Rigidity](formal/Rigidity.lean) and [Reach](formal/Reach.lean) verify the scalar bound, equality data and exponential tail. [Peaks](formal/Peaks.lean) and [Interpolation](formal/Interpolation.lean) verify the signs and interpolation. [SharpDistance](formal/SharpDistance.lean) and [PathEnds](formal/PathEnds.lean) give actual Euclidean vectors for every distance and initial weight. [Krylov](formal/Krylov.lean) and [Layers](formal/Layers.lean) prove independence, orthonormality, two-sided reach and adjacency. [OccupiedStages](formal/OccupiedStages.lean) and [EveryStage](formal/EveryStage.lean) separately rule out zero ground weight by splitting at a supposed empty layer. The physical graph interpretation, dilation for arbitrary pairs, and packaging arbitrary complex code fibers into a tensor product are written arguments.

[The checks](checks/distance.py) reconstruct matrices by orthogonalization and independently test the two operator inequalities on whole input spaces. They include hidden rotations, extra band states, noncommuting and rank-deficient readings, and near-optimal perturbations. Continue to [changes of scale](Decimation.md) and [the continuum](Continuum.md).
