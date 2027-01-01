# A gravitational effect survives at the critical momentum scale

The [escape theorem](GowdyVolumeEscape.md) requires momenta of order the grid size $N$ for simultaneous tight volume readings at two log areas, if the wave energy is left unsubtracted. Here is an explicit family attaining that order. Its two conditional probability laws have a **common subsequential limit** at all readings. The waves still affect that limit.

## A concrete preparation

At log area zero take $X_N(k)=\mathbf1_{[N,N+1]}(k)\,v_N$. Both wave polarizations are present in the [cyclically invariant two-field Hilbert space](GowdyVolumePhysical.md). For $v_N$ use the normalized product over sites of a tent in each field coordinate, with factors $(2-|q_i|)_+(2-|\psi_i|)_+$ in the signed mesh coordinates. The [trial-state estimate](GowdyVolumeTrial.lean) is

$$
 \langle C(0)\rangle_{v_N}\le D N^2,\qquad
 D=9\hbar^2+16+9\hbar^2 e^4+16e^4.
$$

The bound allows arbitrary positive mesh steps. A translation of momentum [preserves the initial position law](GowdyVolumePackLaw.lean). The carrier does diverge. In the classical identification $k=4\pi\epsilon L$ this sends the absolute scale $L$ to infinity. The construction does not describe refinement at fixed finite $L$.

[`example_grid`](GowdyVolumeLimit.lean) takes $N=n+2$, $m=N^2$ field values, both field steps $1/N$ and fixed nonzero $\hbar$. Thus the fields become more finely resolved and their ranges grow. The result also covers every sequence meeting `Refines` for the first field, with positive steps for both fields and fixed nonzero $\hbar$.

## What converges

Let $F_N(b,c)=\Pr_N(G\le c\mid b)$ for log area $b$ and mean log volume $G$. The [signed-clock identity](GowdyVolumeCrossing.md) makes $1-F_N(b,c)$ the probability of crossing volume $c$ by log area $b$. The packet here is entirely in the positive orientation. These same probabilities can be read from the compressed observables there.

There is a subsequence with $F_N\to F$ uniformly on
$\{|b|\le h\}\cup\{|c|\le h\}$ for **every** finite $h\ge0$. In other words, fix any bounded interval for either reference clock. All thresholds for the other clock converge together, including arbitrarily distant tails. This follows from [the common extraction](GowdyVolumeLimitProfile.lean) and [uniform tail control](GowdyVolumeLimitStrips.lean). The result does not require choosing a subsequence for each measurement separately.

* $F(b,\cdot)$ and $1-F(\cdot,c)$ are distribution functions of [normalized probability measures](GowdyVolumeLimitLaw.lean). Both are [absolutely continuous](GowdyVolumeAC.lean). The volume density is bounded by $1/(2\pi)$, and the area density has a finite uniform bound on each compact area interval.
* For every $a<b$ there is $d>0$ with $F(b,c+(3/4+d)(b-a))\le F(a,c)$ for all $c$. In particular, [at some threshold](GowdyVolumeLimitFaster.lean) $F(b,c+3(b-a)/4)<F(a,c)$. Thus the unsubtracted wave effect cannot disappear into the reference drift. This is a statement about marginal probabilities, without assuming joint trajectories.

## The estimates behind the result

At nonzero $k$, follow the wave state under the actual coupled radiation Hamiltonian. For the auxiliary quadratic form $W=k\langle P\rangle+\langle C\rangle+k^2/2$ on unit vectors, [the energy balance](GowdyVolumeEnvelopeEnergy.lean) gives $0\le W'\le 2\langle C\rangle\le4 W$. Also $2W\le 3\langle C\rangle+2k^2$. These estimates use $\|Pv\|^2\le\langle v,Cv\rangle$ and the form of $C'$. They need no commutation of $P$ with $C$.

The [propagated reciprocal energy](GowdyVolumeSharpPacket.lean) for $t\le h$, $h\ge0$, is bounded by $H(h)=e^{4h}(3D+2)$, independent of the cutoff and field-space dimension. The [travel estimate](GowdyVolumeTravel.lean) controls both tails. The fixed momentum width gives [pointwise regularity](GowdyVolumeRegular.lean) in both variables. In the opposite direction the [mesh lower bound](GowdyVolumeGraphMesh.lean) gives $C\ge d N^2$ on $[a,b]$. On the chosen band $N/k$ differs little from one. [The moving threshold estimate](GowdyVolumeFrontCone.lean) bounds any probability deficit at speed $3/4+d$ by $(b-a)d/(\pi N)$.

The limit is established for these clock statistics of a particular prepared family. This proves neither uniqueness across subsequences nor convergence of the radiation fields or the full gravitational constraints.
