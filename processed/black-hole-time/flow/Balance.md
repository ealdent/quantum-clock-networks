# What would count as emission rather than absorption?

A configuration containing radiation can be identified without supplying a date. Declaring that the radiation must have come out of a hole, dissipated into a detector and never returned imposes considerably more. Here are four tests of that distinction.

## 1. Balance in a closed stationary system

Let $K=K^\dagger$ act on a finite space split by projectors $P_j$ into orthogonal sectors. They may include any memory, correlations and degeneracies. The following is an algebraic test using a density matrix, without a time parameter. Define the oriented link quantity

$$
J_{ij}=2\operatorname{Im}\operatorname{tr}(P_i K P_j\rho).
$$

If one independently adopts the usual Schrödinger law this is a probability current into $i$ from $j$ in units with $\hbar=1$. We use it only as a signed interference observable. Changing the order of the labels changes its sign. It is antisymmetric by conjugation and cyclicity of the trace.

For any set of sectors $S$ with sum projector $P_S$, contributions from inside the set cancel. Therefore

$$
\sum_{i\in S,j\notin S}J_{ij}
=-i\operatorname{tr}(P_S[K,\rho]),
\qquad
\left|\sum_{i\in S,j\notin S}J_{ij}\right|
\le \tfrac12\|[K,\rho]\|_1.
$$

The bound uses the traceless Hermitian operator $-i[K,\rho]$ and its positive and negative parts. At exact stationarity every net cut current vanishes. A bridge is its own cut, so the current on that edge is zero. This applies to A–B–C even when the sectors have an arbitrary number of hidden degrees of freedom. A bypass could support circulating signed currents. It still cannot give net transfer across a complete cut.

A marked subset of branches can have a nonzero sign. If $v_j$ are their bounded conditional means, $|v_j|\le1$, with $\sum p_jv_j=0$, then

$$
\left|\sum_{j\in S}p_jv_j\right|\le \min\{p(S),1-p(S)\}.
$$

One bound uses the subset itself, the other its complement. Keeping only favorable detector outcomes can therefore manufacture a misleading asymmetry. In the [four-symbol example](Pointer.md) the two nonzero quadratures precisely cancel. A local moment allowing both signs is not a net outflow probability.

**Limitation.** This proves a restriction on this definition of directed flow. It does not exclude a relational observer experiencing change in a stationary state, which is part of the reason for measuring conditional geometry separately. The [earlier ring analysis](../../../studies/formal/EMERGENCE.md) also distinguishes a probability current from a trajectory.

## 2. The entropy of the hole is already relevant

An optional semiclassical calibration uses the entropy of a nonrotating neutral black hole as a count of available states. With $M=E/c^2$,

$$
\frac{S_{\rm BH}(E)}{k_B}=\frac{4\pi G E^2}{\hbar c^5},\qquad
\frac{S_{\rm BH}(E-\varepsilon)-S_{\rm BH}(E)}{k_B}
=-\frac{\varepsilon}{k_BT_H}\left(1-\frac{\varepsilon}{2E}\right).
$$

Here $1/(k_B T_H)=8\pi GE/(\hbar c^5)$. Black-hole entropy is present even if the exterior observer has never recorded anything. A finite toy hole need not literally have dimension equal to the exponential of this real number. This is a modeling guide to a ratio of degeneracies. In the large-hole approximation a single specified mode with a large gap relative to $k_BT_H$ has a severe weight penalty.

For an undirected Hermitian link define the squared coupling weight $W_{ij}=\|P_i K P_j\|_{\rm HS}^2$. The Hilbert–Schmidt norm squared is the sum of squared matrix elements. $W_{ij}=W_{ji}$. Dividing by the number $d_i$ of source states gives a static conditional weight $w_{ij}=W_{ij}/d_i$. Thus $d_i w_{ij}=d_j w_{ji}$, and on every closed polygon of positive links the products in the two directions agree. An exponential ratio of state counts can favor one description of an edge without any net directional circulation. The weights are not emission rates.

For a uniform mixture on the full fixed-energy shell, $p_i\propto d_i$. Coarse sector entropy and the uncertainty in the sector label obey

$$
-\sum p_i\log p_i+\sum p_i\log d_i=\log\sum_i d_i .
$$

The right side is already the total entropy in dimensionless units. Sorting by a label can change an observer's uncertainty without supplying a new law of thermodynamics. More generally the entropy increase of an unread projective pinching $\mathcal D$ is $S(\mathcal D\rho)-S(\rho)=D(\rho\|\mathcal D\rho)\ge0$ in units with $k_B=1$, since $\log(\mathcal D\rho)$ is block diagonal on its support. A selected outcome has no such universal sign. Taking the pinching **as a physical map with an input and an output** is already a directed premise. This entropy identity cannot by itself derive which state is earlier.

The reciprocal model omits a key ingredient of physical evaporation. The semiclassical calculation distinguishes incoming vacuum modes and thermally occupied outgoing modes on a spacetime with a specified causal structure. An isolated cold exterior removes incoming heat. It does not remove the hole's thermodynamics or make an outgoing state time-symmetric. See [Wald's review](https://arxiv.org/abs/gr-qc/9912119), [Hawking's original paper](https://www.ift.uam-csic.es/sites/default/files/Hawking%20Particle%20Creation.pdf) and the energy-conserving entropy difference in [Parikh and Wilczek](https://arxiv.org/abs/hep-th/9907001). The static count calculation here does not derive that spectrum.

## 3. A collapse compatibility test for a whole class of interactions

Let the only off-diagonal blocks of a Hermitian constraint be $G:B\to A$ and $D:C\to B$ and their adjoints. Diagonal memory interactions are allowed. Let $\mathcal D_C$ remove the blocks linking C to the other two sectors, preserving everything else. Put $Y=\rho_{AC}$, $Z=\rho_{BC}$ and $R=\rho-\mathcal D_C\rho$. Direct multiplication gives

$$
[K,R]_{AB}=-YD^\dagger,\qquad
[K,R]_{AC}=GZ+K_{AA}Y-YK_{CC}.
$$

Use $r(\rho)=\tfrac12\|[K,\rho]\|_1$, and suppose $G^\dagger G\ge g^2 I_B$, $D^\dagger D\ge d^2 I_C$, $g,d>0$. Write $b=\|K_{AA}-a I\|_{\rm op}+\|K_{CC}-a I\|_{\rm op}$ for any common scalar $a$. Then

$$
\boxed{\ d\|Y\|_1\le r(\rho)+r(\mathcal D_C\rho),\quad
g\|Z\|_1\le (1+b/d)[r(\rho)+r(\mathcal D_C\rho)].\ }
$$

For the first bound discard the diagonal pair of blocks in the A versus rest split by averaging the commutator with its negative sign conjugate. The surviving two blocks have equal trace norm. Further compression to AB contracts it. The same argument works for AC. Left multiplication by $G$ or right multiplication by $D^\dagger$ has the indicated lower bound by applying a bounded left inverse or its adjoint. Triangle inequalities give the result. If $K_{AA}=K_{CC}=0$, the second coefficient one is sharp. For a scalar trimer take the normalized state $I/3+tK$ with small $t$, where the only surviving commutator after pinching comes from the AC block.

**Consequence.** If the coherent and nonselectively collapsed descriptions both commute with that same $K$, then $Y=Z=0$. The purported collapse made no change. Any observed exterior B–C interference lower bounds $\|Z\|_1$ and hence the required violation of at least one commutation condition. This includes the detector model in the main note, which uses $G=gI,D=dI$. For an exactly selected C outcome, a normalized state supported in C has $r\ge d$ directly from its BC block. A packet mode completely decoupled from the high mass sector or a detector with dark states need not obey the strict bounds. The trivial case $G=0$, equal diagonal energies and a B–C superposition selected as an eigenstate of their exchange gives a nontrivial pinching with both states stationary.

In the special case of equally sized sectors with $G=gI,D=dI$ and zero diagonal terms, the only common possibility is $\rho=I_3/3\otimes\sigma$ for an arbitrary density matrix $\sigma$ in the aligned frame. Indeed the AB, AC and BC blocks of the pinched commutator force $\rho_{AA}=\rho_{BB}=\rho_{CC}$ and $\rho_{AB}=0$. The parent commutator then forces the other two off-diagonal blocks to vanish. The conclusion concerns this branch collapse, not every possible collapse basis.

## 4. Direction under conjugation

In the neutral spinless model take the real configuration and pointer basis as the reversal convention. Real $K$ makes $\rho^*$ an equally valid stationary state whenever $\rho$ is. Real measurement effects give it exactly the same probabilities as $\rho$. An imaginary quadrature changes sign. Let $A(\rho)=\tfrac12\|\rho-\rho^*\|_1$. Any quantum operation that commutes with conjugation contracts this quantity, by trace distance contraction. In particular a real projective collapse with every outcome retained in a real classical label obeys

$$
\sum_j p_j A(\rho_j)\le A(\rho).
$$

This follows by applying the contraction to the flagged state, whose trace norm is a sum over orthogonal outcome blocks. It excludes creating this sign resource from zero even on a selected outcome of positive probability. The statement presumes outcomes themselves are even under reversal. A measurement with exchanged outcome labels can sort opposite signs from an overall invariant state. A phase-sensitive interaction can also supply the resource. This basis-dependent test is related to the [resource theory of imaginarity](https://arxiv.org/abs/1801.05123). It does not purport to be the physical time reversal of every field including spin, charge and a specified horizon boundary.

One can compare two candidate density matrices without assuming a date. To assert that an actual stochastic collapse happens at some rate, or that the choice of boundary state is generated in one direction, requires an extra physical rule. See [Bedingham and Maroney on time symmetry in collapse models](https://arxiv.org/abs/1607.01940) for related issues. The static tests here cover projective alternatives, without silently adding a stochastic clock.

[Station.lean](Station.lean) proves the finite cut identity given antisymmetry and balance, the compensation bound, the triangle product equality, a resonance identity, and the scalar form of the trimer rigidity test. The operator reductions, entropy relations and trace estimates are written arguments. [check.py](check.py) checks 1,225 stationary scalar trimer examples including their pinched alternatives.
