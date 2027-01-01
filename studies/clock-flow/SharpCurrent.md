# Does a stationary current count changes between readings?

[Study 26](README.md) · [Stationary operations](StaticChoice.md) · [Local and joint access](JointChoice.md)

**For two sharp readings with one intervening channel, the only universally reproducible current is zero.** Six measurement settings supported on three energy levels suffice to expose a nonzero current. We get a lower bound on the largest error in a pair probability difference. In a range of small currents a physical channel realizes the exact bound.

One motivation is the [stationary jump question](StaticSources.md#does-a-stationary-current-force-jumps). For a particular choice of configurations a current can supply the signed part of a proposed flow. Can we dispense with that choice and use a single quantum operation to explain the flow in every sharp basis?

## What would count as a match?

Give a finite Hermitian $H$ and a stationary density matrix $\rho$. Work in a simultaneous eigenbasis, with diagonal entries $E_i,p_i$ respectively. Use $\hbar=1$. On orthogonal projectors set

$$
J(P,Q)=2\,\operatorname{Im}\operatorname{tr}(P H Q\rho).
$$

The sum over $Q$ in a complete measurement vanishes, by stationarity. A nonzero value can circulate around three or more outcomes. Reversing the comparison reverses its sign.

In the proposed experiment the first reading is a rank-one projective measurement with the Lüders update. Apply one fixed quantum channel $\Phi$ and read in the same basis again. For two distinct outcomes the difference between the two possible orders is

$$
D(P,Q)=p(P)T(P,Q)-p(Q)T(Q,P),\quad
p(P)=\operatorname{tr}(\rho P),\qquad
T(P,Q)=\operatorname{tr}[\Phi(P)Q].
$$

This follows from $P\rho P=p(P)P$, even at zero weight. A channel may use the entire state space, arbitrary fresh apparatus, and arbitrary discarded outputs. We require that it sees the postmeasurement system alone with the same preparation of its own resources across settings. Side information about the chosen basis, initial correlations with the apparatus and a different first instrument can change this equation.

Test $D(P,Q)=\tau J(P,Q)$ with one nonzero real $\tau$. Both signs are allowed because we list the first reading in the first slot while a flux convention may put the destination there. No duration has been derived. Bilinearity of $T$ over the reals is the only channel property needed for the lower bound. The same obstruction applies to substituting the linear response of a differentiable family of channels for $\Phi$ and comparing first derivatives.

## Which stationary pairs even have a current?

Write

$$
A_{ij}=p_i E_j-p_j E_i,\quad
\delta_{ijk}=A_{ij}+A_{jk}+A_{ki},\quad
L_A(P,Q)=\sum_{ij} A_{ij}\operatorname{Im}(P_{ij}Q_{ji}).
$$

Expanding the trace and exchanging $i,j$ gives $J=L_A$. If every $\delta$ vanishes, pick any $k$ and put $g_i=A_{ik}$. Then $A_{ij}=g_i-g_j$. These coefficients give zero since the row and column sums of $\operatorname{Im}(P_{ij}Q_{ji})$ vanish for orthogonal projectors. Conversely, on a triple $0,1,2$ take $\omega=(-1+i\sqrt3)/2$ and normalized vectors

$$
u=(1,1,1)/\sqrt3,\qquad v=(1,\omega,\bar\omega)/\sqrt3,\qquad w=\bar v.
$$

For their projectors $P,Q,R$ the three cyclic currents are all $j=\sqrt3\,\delta_{012}/9$. So vanishing on all orthogonal rays, vanishing on all orthogonal projectors, and collinearity of the points $(p_i,E_i)$ are equivalent. Vertical lines count. This criterion includes constant populations, constant energy and every two-level system. A pure eigenstate **can** have circulating current when two unoccupied levels differ in energy. Degeneracy alone decides neither way.

## Six settings

Take a triple with nonzero $\delta$. Cyclically relabel so $p_0\ne r=(p_0+p_1+p_2)/3$, possible since equal populations would give $\delta=0$. All three Fourier rays above have weight $r$. For each of the three cyclic orders of $(u,v,w)$ form

$$
x_s=(2v+s w)/\sqrt5,\quad y_s=(v+2s w)/\sqrt5,\qquad s\in\{+1,-1\}.
$$

Use projectors $X_s,Y_s$. The two bases for each central $u$ are $(u,x_+,y_-)$ and $(u,x_-,y_+)$. Retain the other eigenvectors outside the selected triple. Compare $P$ with each of the four side outcomes. Within a common sign the comparison uses data from **different** bases. Put $a=3/5$, $d=2(p_0-r)/5$. Direct multiplication gives

$$
X_s-Y_s=a(Q-R),\quad p(X_s)=p(Y_s)=r+s d,\qquad
J(P,X_s)=-J(P,Y_s)=a j .
$$

For a table $D$ set $B_s(D)=\sum_{\rm cyc}(D(P,X_s)-D(P,Y_s))$. The equations for the two competing predictions are

$$
B_s(D)=a(2r+s d)C,\quad C=\sum_{\rm cyc}[T(P,Q)-T(P,R)],\qquad
B_s(\tau J)=6a\tau j .
$$

The same $C$ appears for both signs. If each of the twelve differences misses its target by at most $\epsilon$, multiply the two residuals by $2r-d,2r+d$ respectively and subtract. These multipliers are nonnegative. The unknown $C$ cancels, leaving

$$
\boxed{\displaystyle \epsilon\ \ge\ \frac{3}{25}\frac{|p_0-r|}{r}\,|\tau j|.}
$$

This error is in a difference of unconditioned joint probabilities. A uniform bound on errors in the individual ordered probabilities must be at least half as large. If every current vanishes the identity channel fits all bases.

## Is this bound attainable?

Set $B=\tau A/(2r)$. A sufficient range is $\sum_j|B_{ij}|\le p_i$ for each $i$. This always includes a nonzero interval around zero for a full-rank state. Define

$$
\Phi(M)_{ij}=\delta_{ij}p_i\operatorname{tr}M-iB_{ij}M_{ij}.
$$

It preserves trace and fixes $\rho$. In its Choi matrix the subspace spanned by $|ii\rangle$ has block $\operatorname{diag}p-iB$. The other entries are diagonal and nonnegative. In the special block, the row bounds ensure positivity by testing a largest coordinate of an eigenvector. A Gram factorization gives Kraus operators.

On rays $T(P,Q)=p(Q)+L_B(P,Q)$, hence $D(P,Q)=(p(P)+p(Q))L_B(P,Q)$. On all twelve tests $p(P)+p(Q)=2r\pm d$. The absolute error equals the lower bound on every comparison. This is an exact optimum **for these tests** under the budget condition. We make no claim that these six settings maximize the error over possible tests.

## What has been smuggled in?

The definition of $J$ uses only static matrices and a convention for complex orientation. Taking $H$ to be an energy with a fixed sign and scale supplies information beyond a solution space. The competing two-reading experiment assumes an ordering, an update rule, a fixed intervening operation and access to the chosen projectors. Its impossibility supplies no jump rule of its own. In particular it leaves open hidden paths for one distinguished basis, coherent histories, joint records on different subsystems, and measurements that disturb the system in a different way.

## Verification

* [Current and trace](formal/FluxForm.lean), [rank-one update](formal/FluxRay.lean) and [embedding into a larger system](formal/FluxSubspace.lean).
* [Phase rotation](formal/FluxRotation.lean), [two bases at each ray](formal/FluxSettings.lean) and [evaluated probabilities and currents](formal/FluxReadouts.lean).
* [Bilinear obstruction](formal/FluxContrast.lean), [finite error bound](formal/FluxBarrier.lean) and [equivalence with vanishing triangles](formal/FluxVerdict.lean).
* [Positivity](formal/FluxPositive.lean), [Kraus factorization](formal/FluxProcess.lean), [attaining channel](formal/FluxMixer.lean) and [optimality](formal/FluxOptimum.lean).
* [Independent matrix and linear program checks](checks/sharp_current.py) include rotations of the joint eigenbasis and full-space channels on larger systems.

The formal statements begin in a simultaneous eigenbasis with arbitrary finite index set and real coefficients. The conventional interpretation of $\tau$, the physical measurement protocol and the geometric language of collinearity are written explanations.
