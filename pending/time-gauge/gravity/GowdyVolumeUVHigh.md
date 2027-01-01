# Equal initial volume statistics, opposite changes

Fix any nonempty interval of log area, any momentum band of positive width, any finite threshold $c$ and any finite $v\ge0$. Write $M(c)$ for the probability that the spatial mean of log volume is at most $c$. For **every** [implementation](GowdyVolumeUVUnique.md), [`Implements.opposite`](GowdyVolumeUVHighOpposite.lean) gives one step $a<b$ in that interval and a single normalized scale packet $f$ in that band with these properties.

* All preparations have the same initial distribution at **every** threshold. The radiation state is either the vacuum or a balanced excitation with one quantum in each traveling direction of harmonic $n+1$.
* With vacuum input, $M_b(c)>M_a(c)+v(b-a)$ and $M_a(c)>0$.
* With the excitation, $M_b(c)<M_a(c)/2$ for all sufficiently large $n$.

The pair is neutral under circle translations. The scale wavefunction, endpoint phases, area readings and detector are held fixed throughout the comparison. The radiation energy needed here grows with frequency. There is no uniform energy budget in this result. The packet and step can depend on $v$ and the implementation.

## Why the sign switches

The [single-pair propagator](GowdyVolumeUVExcited.lean) approaches a free rotation on fixed occupation states at high frequency. Put $T_n=8\pi(n+1)(e^b-e^a)$, and let $R_n$ exchange levels 0 and 1 of just this pair. For $X=U(a,b)(f\otimes\Omega)$, [the strong comparison](GowdyVolumeUVHighLimit.lean) is
$$
  \|U(a,b)(f\otimes R_n\Omega)- R_n e^{-iT_n/k}X\|\longrightarrow 0 .
$$
The norm is over the whole signed momentum line and radiation product. The comparison state varies with $n$. The proof separates the chosen site, then uses unitarity for domination. The $k$-independent flip commutes with every scale detector. The reciprocal phase sends all mass to the right as $T_n\to+\infty$ and to the left as $T_n\to-\infty$, even on entangled inputs. The [proof](GowdyVolumeUVRunPull.lean) uses nested half-line projections and the absence of a nonzero vector trapped for all reciprocal times.

Hence for **every** fixed $f,a<b,c$ the [excited cumulative probability](GowdyVolumeUVHigh.lean) tends to zero. For $b<a$ it tends to $\|f\|^2$. To combine this with a vacuum increase one must exclude a zero initial probability at the specified threshold. [A small perturbation inside the same band](GowdyVolumeUVPositive.lean) ensures strict positivity while retaining the strict gain. These are statements about two separately prepared ensembles. No sample paths or joint sharp volume measurements at distinct times are assumed.
