# What the field history determines

Fix the balanced radiation representation with signed scale momentum $k$, without the homogeneous wave mode. Let $a$ be a reference log area. For each nonzero frequency $\nu=n+1$, take the bounded position tests
$$
 P_n(g)=\exp\!\left(\tfrac{i g}{2}(Q_{c,n}^2+Q_{s,n}^2)\right),
 \qquad P_n(g;b|a)=U(b,a)P_n(g)U(a,b).
$$
Here $U(a,b)$ carries a state from $a$ to $b$ and satisfies [the individual pair law](GowdyVolumeUVInferBase.lean). Arbitrary scalar endpoint phases depending on $k$ are allowed. The [calibration](GowdyVolumeUVFieldMean.lean) in terms of the original metric wave is $g=2e^{-b}$ at slice $b$.

Let $a$ be an accumulation point of $S\setminus\{a\}$. The conclusion holds even for a sequence approaching from only one side. For a bounded complex-linear $T$ the [exact commutant theorem](GowdyVolumeUVCommutant.lean) gives
$$
 \big[\forall n,g,\, b\in S\cup\{a\},\ [T,P_n(g;b|a)]=0\big]
 \quad\Longleftrightarrow\quad
 (Tx)(k)=c(k)x(k),\qquad c\in L^\infty(\mathbb R).
$$
The same measurable $c$ works for every $x$, with almost-everywhere equality for each $x$. In particular, bounded functions of signed momentum commute with all tests. The tests generate their own commutant's commutant, so these functions are also accessible in the generated von Neumann algebra. Phase coherence between different momenta is invisible there.

A distinct statement concerns the **intersection** of the single-slice algebras. Each one is abelian, and every member at the reference commutes with every Weyl translation in momentum. An observable that belongs to all the transported algebras must therefore be scalar. [The Lean proof](GowdyVolumeUVFieldOnly.lean) uses bounded commutants directly. The conclusion also applies to invariant yes/no questions.

## Why signed momentum appears

For any $p>0$ choose slices $b_j\to a$ in $S$ on one side and [tune integers](GowdyVolumeUVSample.lean) $\nu_j\to\infty$ so that
$$
 8\pi\nu_j(e^{b_j}-e^a)\to p \text{ or } -p.
$$
The [weak limit](GowdyVolumeUVCrossLimit.lean) of $P_{\nu_j-1}(-2)P_{\nu_j-1}(2;b_j|a)$ is multiplication by
$$
 z_p(k)=(2-e^{ip/k})^{-1}
$$
for the positive sign, with the conjugate limit on the other side. The one-pair calculation uses the squeezed vacuum overlap. A [tail argument](GowdyVolumeUVTailSeq.lean) proves the statement between **arbitrary** states of the direct integral. It uses neither a vacuum assumption on those states nor a momentum band.

Commuting with the limit implies commuting with its bounded inverse. Subtraction then gives the characters of $1/k$ at every frequency, with adjoints providing the other sign. [Fourier uniqueness](GowdyVolumeUVGlueChar.lean) implies commutation with all measurable momentum projections. The singleton $k=0$ has zero Lebesgue measure.

## Why every other degree of freedom is constrained

At a fixed site and $k\ne0$, the transported position has coefficients $c,d$ of equal norm in the two-component description. The [initial derivative](GowdyVolumeUVTransverse.lean) of $c-d$ is $i\,8\pi\nu e^a/k$. Thus the positions separate for all sufficiently close distinct slices. A [conjugation by a reference shear](GowdyVolumeUVTwoStep.lean) produces the opposite shear with a suitable strength.

The required slice and strengths depend on $k$. Putting them straight into the experimental assumptions would already assume momentum control. Instead, take a single **countable** collection of slices with rational strengths. The projection result implies $\|(Tx)(k)\|\le\|T\|\|x(k)\|$ almost everywhere for each fixed input. This permits simultaneous null-set removal for all countably many words. [Strong approximation at each momentum](GowdyVolumeUVRecoverShear.lean) now suffices to obtain commutation with the opposite shear.

[The sum of the two generators](GowdyVolumeUVOpposite.lean) separates all occupation numbers. The first generator connects each number to its neighbor. Differentiating matrix elements between moving number states avoids any demand that $T$ preserve an unbounded operator domain. The scalar conclusion extends through the [infinite product](GowdyProductBounded.lean) and [direct integral](GowdyVolumeUVBoundScalar.lean).

## Scope

The statement concerns the algebras of the specified tests. It does not require simultaneous sharp measurements at incompatible times. It uses arbitrarily high frequencies and exact commutation. It gives no bound on a finite laboratory resolution.

The [history result](GowdyVolumeUVFieldClock.md) describes a clock coordinate before imposing the constraint. Here one fixes a physical reference and asks which bounded field functions remain representable by positions alone at all the chosen readings. Other relational observables can still exist. [Torre's classical constraint analysis](https://arxiv.org/abs/gr-qc/0508008) [[1]](https://consensus.app/papers/torre-observables-for-the-polarized-gowdy-model/w:7ac00943-e51d-47d2-891c-e8e810daa76e/?utm_source=chatgpt) addresses a larger phase space and a different question. In particular this calculation does not classify all Dirac observables of Gowdy gravity.
