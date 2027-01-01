# The cost of a readable record

[Study 26](README.md) · [A stationary ruler](Ruler.md) · [Quantum transmission](Broadcast.md) · [Large registers](LabMemory.md)

Suppose writing a message means applying a unitary to the vacuum within a bounded region of the reconstructed [flat model](LightCone.md). Keep the reader in the same region or enlarge it to one containing both. Two different resource questions arise. How many alternatives can a reader identify? How low can the chance of a wrong answer be?

## Charge the two sides separately

Use $u=t+x,\ v=x-t$ and a diamond
$$
D=W(u,v)\cap W(u+a,v+b)',\qquad a,b>0.
$$
Here and below $D$ denotes its algebra. For a unitary $C\in D$, $\xi=C\Omega$, put
$$
p=\langle P\rangle_\xi,\quad q=\langle Q\rangle_\xi,\quad
K(C)=\pi(ap+bq).
$$
This is $2\pi R\langle H\rangle_\xi$ for a rest diamond of spatial radius $R$, with $\hbar=c=1$. For the two enclosing wedge algebras the relative entropies obey
$$
S_{W(u,v)}(\xi\Vert\Omega)+S_{W(u+a,v+b)'}(\xi\Vert\Omega)=2K(C).
$$
Indeed the first term is minus the expectation of the first modular logarithm and the second is **plus** the expectation of the second one. The modular operator for the commutant is the inverse. Subtract the translated generators by the [affine law](Ruler.md). This gives the sum even though $C$ need not belong to the inner right wedge. Use smooth vectors first. The finite-energy extension is discussed below.

Every measurement in $D$ is available on either side. Its classical relative entropy comparing $\xi$ to the vacuum is bounded by each term by data processing, hence by $K(C)$. The same holds for quantum relative entropy on $D$. This is a version of the Bekenstein bound. See [Longo, Theorems 3.2 and 3.3](https://arxiv.org/pdf/2409.14408#page=11) and [Hollands and Longo](https://arxiv.org/pdf/2501.03849). Here the two modular charges and their difference are available directly from the reconstructed geometry.

## Messages and reliability

Use any finite list $C_i$, with prior $m_i$. For a finite measurement let $P_i$ be its output law on $C_i\Omega$, $P_0$ the law on the vacuum, and $\bar P=\sum_i m_iP_i$. In nats,
$$
I(\text{message};\text{output})+D_{\rm KL}(\bar P\Vert P_0)
=\sum_i m_i D_{\rm KL}(P_i\Vert P_0)
\le\sum_i m_i K(C_i).
$$
In particular $n$ fair bits read reliably require a budget growing with $n$. If all records must fit in one rest diamond with mean energy at most $E$, the upper bound is $2\pi RE$ nats. Allowing the diamond to grow changes the conclusion.

More sharply, let the reader have $N\ge2$ guesses, success at least $s>1/N$ for **every** message. Write
$$
d(p\Vert q)=p\log(p/q)+(1-p)\log((1-p)/(1-q)).
$$
For **one and the same** label $i$ we must have
$$
\boxed{K(C_i)\ge d(s\Vert 1/N),\qquad
       K(C_i^*)\ge d(1/N\Vert s).}
$$
The second is the energy of running the inverse unitary on the vacuum. It can be different. Choose a guess of vacuum probability at most $1/N$. Compare the binary event of guessing that word to its complement. In the reverse comparison conjugate both states and the event by $C_i^*$, bringing $C_i\Omega$ back to the vacuum. Enlarge the success probability or decrease the reference probability and both binary divergences increase, by the three-point identity in [BinaryRead](formal/BinaryRead.lean). This proves the two bounds.

Thus a reversible family with $K(C_i),K(C_i^*)\le K$ has
$$
s\log N\le K+\log 2,\qquad
(1-1/N)\log\frac1{1-s}\le K+\log 2 .
$$
These separate an alphabet cost from a reliability cost. No finite-energy assumption is needed to rule out zero error here. The vacuum is separating for the room, and the same holds after a unitary inside it. Every nonzero positive effect in the room therefore has strictly positive probability on **every** message. This is specific to unitary writers and a bounded common region. A proper isometry, a selected measurement result, an extra blank system or a global decoder changes the question.

## Finite energy and domains

For a bounded local operator $A$, the two wedge spectral laws of $X=-\log\Delta$ on $A\Omega$ have exponential moment $\langle e^{-X}\rangle=\|A^*\Omega\|^2$ by the Tomita identity. The charges on the two sides, divided by $2\pi$, add formally to $aP+bQ$. The following justifies this for a vector of finite mean energy even when neither infinitesimal boost acts on it as a vector.

One can first enlarge both wedges outward by an arbitrarily small positive amount, keeping the new two sides fixed. Smear $A$ with a smooth positive approximate identity in translations and boosts. Its support can be chosen to keep all translates in the enlarged region. Applied to the vacuum, these smears converge in the form norm of $H$. Translations preserve that norm and boosts act strongly continuously in it by the joint spectrum, with energy multiplier bounded by $e^{|s|}$ at rapidity $s$. In detail, truncate to compact energy, use strong continuity and the bounded shifted cutoff there, then control the tails uniformly. Smearing yields smooth vectors. Both signed expectations have a common lower bound from the exponential moment and their sum is bounded. Lower semicontinuity of the positive parts and uniform integrability of the negative parts therefore give finite first absolute moments on the unsmeared vector and an upper bound on their sum. For the original wedges, take the enlarged corners back to the original ones. The spectral laws vary weakly by strong continuity of translations and the exponential moments stay fixed. This gives the same upper bound in the limit.

For the exact sum, the expectation of each modular unitary now has a derivative by its first absolute moment. Their product on the same vector has derivative equal to the sum, since $\|(e^{itX}-1)\xi\|=o(\sqrt{|t|})$ by spectral dominated convergence. The product is a translation by the [boost covariance formula](Ruler.md), with first derivative giving $aP+bQ$ in rapidity units. Its expectation is differentiable by finite energy. This proves equality. The argument also works summed over finitely many components of a vector. [The boost estimate](Broadcast.md) only needs the upper bound.

[EntropyPlane](formal/EntropyPlane.lean) and [PriceOfWords](formal/PriceOfWords.lean) check the affine subtraction and simultaneous word bounds. [AverageSignal](formal/AverageSignal.lean) proves the output identity and inequality for finite positive laws. Zero-prior labels and zero effects can be deleted. The modular identities, form-domain argument and data processing on operator algebras are written inputs.
