# Recovering a clock's complex amplitudes with two families of triples

A clock supplies $N+1$ dates in a row. It is possible to recover all its complex return amplitudes on this grid up to an energy shift using just $N$ different triple tests, with a **worst-case error bound independent of $N$**. The choice of triples matters. Taking the first gap always equal to one step can be arbitrarily badly conditioned on the same clocks.

The result concerns a pure clock. Time labels, uniform spacing, access to the complex part of a triple and repeated preparations are resources. The number of tests here counts distinct configurations. Measuring each expectation to fixed accuracy and simultaneous confidence costs additional copies. This is a different experiment from recovering the [dates themselves from pairwise comparisons](RECOVERY.md).

## 1. Design and guarantee

Write $F_i=\mathbb E e^{i_{\rm c} i h X}$ where $i_{\rm c}=\sqrt{-1}$, $h$ is the mesh and $X$ has any probability law. Equivalently $F_i$ is the return amplitude of the $i$th power of a unitary. Use the convention
$$
 B_{ij}(F)=F_i F_j\overline{F_{i+j}} .
$$
This is the cyclic overlap at dates $0,i,i+j$, in step units. The configuration with $i=0$ is just a squared pair overlap. Test

1. $B_{ii}$ for $1\le i\le \lfloor N/2\rfloor$,
2. $B_{i,N-i}$ for $0\le i\le\lfloor N/2\rfloor$.

When $N$ is even the two middle entries coincide. Count them once. The two families have $N$ different entries for $N\ge1$, one real and the rest complex. We know $B_{00}=1$ for free. Exchanging the two gaps leaves the invariant unchanged.

**Theorem.** Let $G$ be another such sequence, with any other step, including a negative one. Suppose for some $a>0$ and $0\le d\le1/4$ that
$$
 |B_{ij}(F)|\ge 2a,\quad |B_{ij}(F)-B_{ij}(G)|\le ad\quad\text{on the tests},\qquad
 2-2|F_1|+8d\le(a/16)^2.
$$
Then
$$
 \boxed{\inf_{c\in\mathbb R}\max_{0\le j\le N}|F_j-e^{i_{\rm c}jc}G_j|\le(4+3\pi)d.}\tag{1}
$$
[Lean proof of the theorem and zero-error corollary](ModularTime/TriangleRecovery.lean). The constants are sufficient. For an interval $[0,T]$ with nonvanishing characteristic function take $a=\tfrac12\min_{[0,T]}|F|^3$. As $h=T/N\to0$ and the error tends to zero, the hypotheses hold eventually by continuity alone. No moments are required. In particular the second law may change with $N$. There is no assumption that it has a small step in energy units.

### Why these two families work

[**Sizes.**](ModularTime/SliceModulus.lean) The tested magnitudes for both sequences are at least $a$. This bounds each input magnitude below by $a$, using the endpoint tests and the upper bound one. Put $u_i=\log |F_i|-\log|G_i|$. Taking logarithms of the test magnitudes gives
$$
 |2u_i+u_{2i}|\le d,\qquad |u_i+u_{N-i}+u_N|\le d.
$$
Thus $|u_N|\le d/2$. With $M=\max|u_i|$, the first half satisfies $|u_i|\le(M+d)/2$. Reflecting the second half into the first costs at most $3d/2$ more. Thus $M\le4d$. Exponentiation on the negative half-line cannot increase the difference.

[**Unwrapping.**](ModularTime/SlicePositive.lean) Write $f_i=F_i/|F_i|$, similarly $g_i$. Since the random phase $V=e^{i_{\rm c}hX}$ has modulus one,
$$
 |F_{j+1}-f_1 F_j|^2
 =|\mathbb E V^j(V-f_1)|^2 \le \mathbb E|V-f_1|^2=2-2|F_1|.
$$
The same holds for $G$, with $2-2|G_1|\le 2-2|F_1|+8d$. Normalizing costs a factor of at most $2/a$, so the differences for $f,g$ are at most $1/8$ each. Consequently for $z_j=f_j\bar g_j$ we have $|z_{j+1}-z_1 z_j|\le1/4$. We can lift $z_j=e^{i_{\rm c}(jb+v_j)}$ with $e^{i_{\rm c} b}=z_1$, $v_0=0$ and $|v_{j+1}-v_j|\le \pi/8$. This uses the arc bound $|\theta|\le(\pi/2)|e^{i_{\rm c}\theta}-1|$ on $[-\pi,\pi]$.

[**No missed turn.**](ModularTime/SliceLift.lean) The normalized triangle differences in chord distance are at most $2d$. Both sequences
$$
 2v_i-v_{2i},\qquad v_i+v_{N-i}-v_N
$$
therefore lie within $\pi d$ of multiples of $2\pi$. Each starts at zero and changes by at most $\pi/2$ per step. The multiple stays zero. Subtract the line $iv_N/N$ from $v_i$, which leaves these two expressions unchanged. The new endpoints are zero. The same maximum argument as for sizes now gives $M\le3\pi d$. Recombining moduli and phases gives (1). [Angle estimates](ModularTime/SliceAngle.lean) · [Lift construction](ModularTime/SliceRay.lean) · [Recombination](ModularTime/SliceMotion.lean)

## 2. Explicit inversion

No search over physical spectra is needed. Use logs of magnitudes for the size equations and phases unwrapped by nearest successive differences for the phase equations. Start both phase lists at zero. In the phase problem fix the linear ambiguity by setting the endpoint phase to zero.

Let $D_i,R_i$ denote the diagonal and endpoint lists after this transformation. Let $s=1$ for sizes and $s=-1$ for phases. For the unknowns $x_i$ set $x_0=0$, and set $x_N=R_0/2$ for sizes or $x_N=0$ for phases. The remaining equations are
$$
 x_i=(D_i-s x_{2i})/2\quad(1\le i\le N/2),\qquad
 x_j=R_{N-j}-s x_N-x_{N-j}\quad(N/2<j<N).
$$
Always substitute the second formula if $2i$ is in the upper half below $N$. This gives a contraction on the lower half with sup norm at most $1/2$. Fixed-point iteration to accuracy $\tau$ takes $O(N\log(1/\tau))$ operations for bounded data. For exact algebraic solution each equation references at most one other variable. Evaluate chains from their endpoints, and solve each cycle by one substitution around it, with closing multiplier of magnitude at most $1/2$. This takes $O(N)$ arithmetic operations.

The direct inversion also handles small errors that need not come from a clock. Under the reference hypotheses of (1), suppose the measured complex numbers differ from the true tests by at most $ad$. Treat the pair at $i=0$ as real positive. The log errors are at most $d$ and the principal angular errors at most $\pi d$. The true unwrapped lists change by at most $\pi/4$ per step by the **single** sequence increment bound for $f$. Adding two errors still leaves each increment strictly below $\pi$. Nearest successive unwrapping therefore preserves the absolute phase errors, even if the lists cross several turns. For even $N$ the shared entry has identical lifts, since both true expressions agree there. The same two maximum estimates apply. Clamp the recovered logs to at most zero before exponentiating. The bound $(4+3\pi)d$ follows with the clock in the corresponding endpoint convention. A noisy output need not itself be a positive definite sequence. The algorithm and this last error argument are written proofs.

## 3. Limits and optimality

**The count cannot be improved on an open class.** For fixed $N$, take a strictly positive smooth density on the energy circle concentrated near zero, with strict slack in the reference inequalities. Arbitrarily small real sine and cosine perturbations in the first $N$ modes realize a full neighborhood of $N$ complex amplitudes by orthogonality, while preserving normalization and positivity. Fix the phase of the first amplitude to zero by a shift. This leaves $2N-1$ real parameters on an open set. Fewer than $N$ complex scalar tests cannot determine that set continuously and injectively, by invariance of domain after padding the outputs with zeros. This applies to fixed configurations on the unrestricted spectral class. Known finite support or a specified parametric family can change the count.

**The mesh condition matters.** At $N=6$ take the densities on $[0,2\pi]$ proportional to
$$
 1+2b\sum_{j=1}^{6}\epsilon_j\cos(jx),\qquad 0<b<1/12 .
$$
Compare all signs positive with only the third sign changed. These are positive on the entire circle. All six tests agree, since the third harmonic enters only squared. Equality at the first harmonic rules out a nontrivial linear correction. Hence even noiseless comparisons can fail on a coarse grid.

**Simple forward recursion can fail uniformly.** Take $F(t)=(2+e^{i_{\rm c}t})/3$ and $G(t)=e^{i_{\rm c}t}\overline{F(t)}$ on $[0,\pi]$. All pair magnitudes agree. At even $N$, the equal triangle at $\pi/2$ has imaginary part $4/27$ for $F$ and $-4/27$ for $G$. No linear phase can bring the amplitudes within $8/81$ in sup distance, by telescoping the three factors. Yet *every* triangle of the form $B_{1,j}$ differs by $O(1/N)$, since at zero first gap both reduce to the same squared magnitude and both laws have bounded support. Thus it is essential to ask **which** linear number of tests is used.

[Reproducible implementation and checks](verification/triangles.py) cover inversion, the counterexamples, missing phases and noisy tests.

## 4. Literature

* Bispectral reconstruction of phases **and** magnitudes goes back at least to [Bartelt, Lohmann and Wirnitzer](https://opg.optica.org/ao/abstract.cfm?uri=ao-23-18-3121). [Petropulu and Pozidis](https://www.researchwithrutgers.org/en/publications/phase-reconstruction-from-bispectrum-slices/) use two consecutive slices to recover phases up to ambiguities for a linear time-invariant system. [Bendory et al., Proposition II.2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5966049/) give a stable inverse of the full bispectrum with signal-dependent constants and a discrete shift ambiguity.
* [Mataigne et al., Theorem 4.1 and Appendix C](https://arxiv.org/pdf/2407.07655#page=15) include the known linear-size selection for a cyclic group, with recovery by stepping through a generator. [Mathe et al.](https://arxiv.org/abs/2605.07270) implement selective group bispectra. [Bendory, Edidin and Kreymer](https://arxiv.org/abs/2103.01551) give generic recovery from a linear number of linear combinations of higher-order spectra.
* The candidate contribution here is a particular **minimal** selection on a finite non-wrapping interval with a continuous energy-shift ambiguity, a dimension-independent sup error estimate on a specified observable class, and a use of positivity that is uniform over all candidate spectra. The spectral law itself is not determined by a finite grid. The [cost of reversing the clock](REVERSE.md) is one use for this guarantee.
