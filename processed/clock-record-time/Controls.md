# Two checks on apparent direction

## Matched disturbance in a binary reader

Consider the relation $|j\rangle\phi\mapsto |j\rangle U_j\phi$ with independent finite memory state $\tau$. Absorb $U_0$ by a common rotation and write $U=U_0^\dagger U_1$. This is an assumed reversible comparison, not a derivation of its occurrence. The magnitude of the clock coherence factor is $v=|\operatorname{tr}\tau U|$. The memory's ability to identify the reading is measured by $D=\|\tau-U\tau U^\dagger\|_1/2$ with equal-prior success $(1+D)/2$. The familiar upper bound $v^2+D^2\le1$ follows by purifying and tracing out the reference, cf. [Englert](https://doi.org/10.1103/PhysRevLett.77.2154). A purification is a mathematical aid. A reader with access to it is a different device.

**A lower bound when the spectrum is trusted.** For dimension at least two let $a,b$ be the two largest eigenvalues of $\tau$, and $h=(2a-1-v)_+$. The exact minimum over unitaries with that visibility is

$$D_{\min}^2=h(2(a-b)-h).$$

For $h=0$ choose commuting phases. Sums of complex vectors with lengths the eigenvalues sweep all magnitudes from $(2a-1)_+$ to one by the polygon inequality and continuity. For $h>0$ put $u=|U_{11}|$ in a descending eigenbasis. The case $u=1$ cannot give $h>0$. Write the column and row outside that entry as $\sqrt{1-u^2}\,y$ and $\sqrt{1-u^2}\,z^\dagger$ for unit vectors $y,z$. Let $T$ be the rest of $\tau$ and $g=a-\min(y^\dagger T y,z^\dagger Tz)\ge a-b$. The absolute spectral norm of the traceless Hermitian difference of memory states is at most $D$. Applying the corresponding commutator to the first basis vector and doing the same for the adjoint gives $D\ge g\sqrt{1-u^2}$.

For the lower block $B$ of $U$, its two absolute values are $I-(1-u)zz^\dagger$ and $I-(1-u)yy^\dagger$. A singular vector expansion and $2|r s|\le |r|^2+|s|^2$ on each diagonal entry bound $|\operatorname{tr}TB|$ by the mean of the two weighted traces of these absolute values. Thus $v\ge 2a-1-g(1-u)$. It follows that $0\le gu\le g-h$, so $D^2\ge g^2-(g-h)^2\ge h(2(a-b)-h)$. Equality uses the real reflection with first row $(u,\sqrt{1-u^2})$ and second row $(\sqrt{1-u^2},-u)$ on the leading pair, $u=1-h/(a-b)$, and minus identity elsewhere.

**A matched control with no blank.** Use $\tau=(I+rZ)/2\otimes I/2$, $0<r<1$, with $X,Z$ the usual qubit flip and sign. Take

$$U_\theta=v I+i\sqrt{1-v^2}(\cos\theta Z+\sin\theta X)\otimes Z.$$

Here the tensor product in the second term is taken before adding the identity. The clock channel is the same for every $\theta$, including the phase of its coherence factor. The second factor has zero mean sign. Resolving its two signs gives $D=r\sqrt{1-v^2}|\sin\theta|$. At zero angle no reading can be extracted from the memory. At right angle the memory is informative whenever $v<1$. Any test confined to the reduced clock channel, even with an independent entangled reference, gives identical statistics. The information may live in larger correlations if an external purification is accessible. Compare [mixed environments](https://arxiv.org/abs/0911.4307) and [decoherence without entanglement](https://arxiv.org/abs/1907.12447).

## Reversing a binary influence comparison

Let $A,B$ be Hermitian signs on the same physical space, and let $P$ specify an allowed sector. For $R_A^\pm=(I\pm iA)/\sqrt2$, take the difference between probabilities of the positive $B$ answer under those two comparisons. Expansion gives

$$D_{A,B}(\rho)=\tfrac i2\operatorname{tr}\rho[B,A]=-D_{B,A}(\rho).$$

The average of the two conjugations by $R_B^\pm$ is $(\rho+B\rho B)/2$, exactly the channel for an unread projective check of $B$. On a sector input **each** conjugation has the same departure as that check, since $(I-P)R_B^\pm P=\pm i(I-P)BP/\sqrt2$.

Even the full flip versus identity contrast $g(\rho)=\operatorname{tr}\rho(ABA-B)/2$ equals $-D_{B,A}(R_A^+\rho R_A^{+\dagger})$. The shifted comparison state matters. If the set $S$ of physically accessible states is restricted and $\delta$ is the maximum over $\rho\in S$ of the distance in trace distance from $R_A^+\rho R_A^{+\dagger}$ to $S$, then

$$\sup_S |g| \le \sup_S |D_{B,A}|+2\delta.$$

Indeed a difference of two probabilities changes by at most twice the trace distance. For $A=X,B=Z$, take the image of the qubit ball under dephasing with factor $v\in[0,1]$. The respective suprema are $1,v$ and $\delta=(1-v)/2$. The ellipsoid contains the radius-$v$ ball and the tilted pole attains this distance. The bound is sharp. Both memory examples above give precisely the same ellipsoid.

None of this proves that the backward control is physically available. A phase adjustment, measuring a sign, changing a physical setting and choosing the state on which to do it are different capabilities. Signal transfer through an ordered apparatus is also a different comparison. A failed reverse test should identify the physical source of restricted access. Compare [Janzing and Decker](https://arxiv.org/abs/0708.1505) on capacity for controlled unitaries and [Ferradini, Mazzola and Vilasini](https://arxiv.org/abs/2603.12283) on changing directions in tensor networks.

[Exchange.lean](Exchange.lean) uses $a=iA,b=iB$ and clears normalization factors in the four operator identities. [Record.lean](Record.lean) checks the visibility bound after the spectral estimates. [check_record.py](check_record.py) tests the formulas in finite examples.
