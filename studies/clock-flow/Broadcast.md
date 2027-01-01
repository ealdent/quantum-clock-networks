# How big must a later clock be to recover a qubit?

[Study 26](README.md) · [Two clocks](LightCone.md) · [Memory](LabMemory.md) · [Particles](Velocity.md) · [Matching example](Packets.md)

There is a difference between a memory in the global state and a memory a small clock can read. In the flat two-clock model, leave an encoded system alone. A reader with a spacetime footprint growing **sublinearly** in its waiting time eventually loses the ability to recover an unknown qubit above the classical fidelity ceiling. The speed and energy of the particles do not have to be known. There is also a cost law for an adjustable writer. A massive field realizes its scaling.

The idea is geometric. A tiny boost can move a sufficiently distant receiver completely out of causal contact with the original receiver while scarcely changing the initial quantum state. Good recovery in each copy would permit cloning. The argument allows the decoder to depend on the date and change arbitrarily fast with that date.

## What is tested

Send half of a normalized maximally entangled state of dimension $d\ge2$, keeping a reference. The encoding can be any fixed channel into normal states of the field. Purify with an environment and let $\psi$ be the resulting unit vector. The receiver can use **any** channel out of its room algebra with $d$-dimensional output. Equivalently its adjoint is a unital completely positive map $M_d\to\mathcal R$. It has no other input correlated with the reference. Let $F$ be the probability that a Bell test on the recovered system and reference accepts the original state. A perfect decoder has $F=1$. A measure-and-prepare decoder has $F\le 1/d$ by the overlap of a product state with the Bell vector. In the usual pure-state average fidelity these two numbers are $1$ and $2/(d+1)$.

Use null coordinates $x=t+z,\ y=t-z$, relative to a fixed boost center, and a later rectangular room
$$
[a,c]\times[b,e],\qquad 0<a<c,\quad 0<b<e.
$$
Define its rapidity width and the boost modulus on the prepared state
$$
r=\max\{\log(c/a),\log(e/b)\},\qquad
\delta(s)=\|(D_s-1)\psi\| ,
$$
where the boost acts only on the field. For every integer $k\ge1$,
$$
\boxed{\displaystyle
F\le\frac1d+\frac{1-1/d}{k}
+\max_{|s|\le (k-1)r/2}\delta(s).} \tag{1}
$$
Any larger width works as well. For fixed input and $r\to0$, first hold $k$ fixed and then let it grow. Strong continuity gives $\limsup F\le 1/d$. In particular the rest diamond centered at time $T$ with radius $w=o(T)$ has this property. It holds uniformly in the decoders. It does not rule out an actively relayed signal, a side channel, classical records, or a reader occupying a finite fraction of the interval.

## Proof of the finite bound

Take boosts $s_j=(j-(k-1)/2)r$, $j=0,\ldots,k-1$. They multiply $x$ by $e^{s_j}$ and $y$ by $e^{-s_j}$. Successive rectangles are disjoint or just touch in both coordinates, in opposite orders. The [wedge order](LightCone.md) therefore makes all their algebras commute, including at contact.

Apply the same decoder at every boosted location. For the $j$th decoder the success probability on $D_{s_j}\psi$ is $F$. On the common input $\psi$ it differs by at most $\delta(s_j)$. For a projection $P$ this follows by centering at $1/2$ and using $\|2P-1\|=1$.

**Why the outputs can be considered together.** For a unital completely positive map $\Phi$ the block matrix $[\Phi(e_{ab})]$ is positive. Its positive square root has entries $V_{ia}$ in the same local algebra, with $\sum_i V_{ia}^*V_{ib}=\Phi(e_{ab})$. Stacking those entries gives an isometry $V$ from the field into the field times an output and an auxiliary copy of dimension $d$. The output matrix units have the required compression. If actual matrix units on an enlarged common space are preferred, extend the column by
$$
\begin{pmatrix}0&V^*\\ V&1-VV^*\end{pmatrix}.
$$
It is a self-adjoint unitary. Add $d-1$ idle dimensions so the upper input block can itself carry $M_d$. Use independent finite auxiliaries for the receivers, in their first state. Distinct lifted output matrix algebras commute since their field entries commute. The algebra of each auxiliary can be assigned to a point strictly inside its room, included in the enlarged wedges containing that point. This preserves inclusion and the order test by compression. No Hilbert space tensor product of the room algebras is required.

Write $P_j$ for the normalized Bell test on the reference and output $j$. In matrix units $P_j=\sum_{a,b}R_{ab}U^j_{ab}/d$. Multiplying them gives $P_iP_jP_i=P_i/d^2$ for $i\ne j$. Thus
$$
\left\|\sum_j P_j x\right\|^2
\le (1+(k-1)/d)\sum_j\|P_j x\|^2 .
$$
Take the inner product with a unit $x$ and apply Cauchy–Schwarz to bound the sum of Bell probabilities by $1+(k-1)/d$. Averaging proves (1). This is the standard symmetric cloning bound. See [Keyl and Werner](https://arxiv.org/abs/quant-ph/9807010) and [Kay, Kaszlikowski and Ramanathan](https://arxiv.org/abs/0901.3626).

### A stronger channel statement

In fact for any fixed finite input and output dimensions the accessible channels approach the measure-and-prepare set in diamond norm as $r\to0$. Take the joint decoder above and average over permutations of the $k$ outputs. Its one-output channel $\bar\Phi$ has a $k$-symmetric extension. It differs from the original channel in diamond norm by at most
$$
2\max_j\|(D_{s_j}-1)V_{\rm enc}\|,
$$
where $V_{\rm enc}$ is a fixed encoding isometry with field and environment output. Compare the initial pure vectors with any extra reference, then use contraction under partial trace and decoding. The maximum tends to zero for fixed $k$ by finite input dimension.

For output dimension $d$, the channel
$$
\frac{k}{k+d^2}\,\bar\Phi+\frac{d^2}{k+d^2}\,{\rm Depol}
$$
is measure-and-prepare. To see the dimension factor, purify the permutation-invariant extended Choi state by vectorizing its square root against a conjugate copy. It is invariant under permutations of the $k$ **pairs** of original and conjugate outputs. Trace out the conjugate input reference. Apply [Navascués, Owari and Plenio, Theorem 2](https://arxiv.org/pdf/0906.2731#page=3) to the resulting Bose-symmetric extension with pair dimension $d^2$, then discard the conjugate output. The resulting separable Choi state has the displayed form, since tracing out its output gives the normalized identity on the input reference. The added channel distance is at most $2d^2/(k+d^2)$. Take the limits in the same order as before.

This permits classical information to survive. Under additional scattering hypotheses [a different argument](Velocity.md) shows that even classical information about a fixed input is lost from sublinear rooms on the scattering sector. Compare previous relaxation results with phase-space hypotheses in [Dybalski, Corollary 2.4](https://arxiv.org/pdf/0706.4049#page=7) and [Corollary 3.4](https://arxiv.org/pdf/0905.2050#page=13).

## Allow the source to change with the delay

Write with a unitary matrix $C=[C_{ij}] \in M_d\otimes D$ where $D$ is the source room, a rest diamond of radius $R$ centered at zero. The auxiliary qudit is initially entangled with the reference. After encoding it is unavailable to the decoder. In particular
$$
\psi=d^{-1/2}\sum_{ij}|j\rangle_{\rm ref}|i\rangle_{\rm aux} C_{ij}\Omega .
$$
Let $E$ be the mean field energy in this vector. For the two bounding wedges $W(-R,-R)$ and $W(R,R)'$ use $X_\pm=-\log\Delta_\pm$ on the field. If $\mu_\pm$ denote their laws on $\psi$, then
$$
\int e^{-x}d\mu_\pm=d^{-1}\sum_{ij}\|C_{ij}^*\Omega\|^2=1,
\qquad
\int x\,d\mu_++\int x\,d\mu_-=4\pi R E .
$$
The first identity uses the rows of the unitary. The second uses the [two modular charges](Messages.md), also valid here by the componentwise argument. Pick the smaller mean, at most $2\pi R E$. Its center is one of the spatial ends of the writer. At that center the boost generator is $X/(2\pi)$ up to sign.

Here is the scalar estimate that removes any need for a second moment. Put $g(x)=e^{-x}-1+x$. For all real $x,t$,
$$
x^2\le(2+|x|)g(x),\qquad
1-\cos(tx)\le (|t|+t^2) g(x).
$$
For positive $x$ the first follows by differentiating $x-2+(x+2)e^{-x}$, and $g(-x)\ge g(x)$. For the second multiply by $2+|x|$, applying $2(1-\cos y)\le y^2$ and $1-\cos y\le |y|$ to the two terms. Integrating gives
$$
\delta(s)^2\le 2|s|(1+|s|/(2\pi)) R E .
$$

If $T>R+w$, either center admits the width
$$
r=\log\frac{T-R+w}{T-R-w}.
$$
Substitute the last estimate into (1) to obtain
$$
F\le\frac1d+\frac{1-1/d}{k}
+\sqrt{(k-1)r\big(1+(k-1)r/(4\pi)\big)RE}.
$$
For instance $k=2$, $2w\le T-R$, $r\le4w/(T-R)$ give
$$
\boxed{\quad F\ge7/8\quad\Longrightarrow\quad
320\,w R E\ \ge\ T-R.\quad}
$$
The constant is conservative. At fixed high accuracy the inverse dependence on the fractional aperture $w/T$ can be attained by [a localized packet writer](Packets.md). The finite energy law uses the specified writer, including its ancillary dimension. Equation (1) needs no energy promise or prescribed writer at all.

## Verification

[BellBlock](formal/BellBlock.lean), [BellOverlap](formal/BellOverlap.lean), [BellTest](formal/BellTest.lean) and [Sharing](formal/Sharing.lean) derive the matrix-unit and monogamy inequalities. [BoostPacking](formal/BoostPacking.lean), [BoostFidelity](formal/BoostFidelity.lean), [QuantumReader](formal/QuantumReader.lean) and [ThinLabs](formal/ThinLabs.lean) give the geometric and limiting argument. [ModularChange](formal/ModularChange.lean), [BoostPrice](formal/BoostPrice.lean), [Sender](formal/Sender.lean) and [ReadingCost](formal/ReadingCost.lean) prove the spectral and size estimates. The bridge to actual field states and decoder dilations and the channel extension argument are written. [Checks](checks/broadcast.py) exercise the Bell spectra, message bounds, modular drift formula and boosted rectangles.
