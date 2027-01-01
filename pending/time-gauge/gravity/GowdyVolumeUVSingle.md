# Three identical readings on one orbit

[`triple_reading`](GowdyVolumeUVSingle.lean) strengthens the [two-preparation comparison](GowdyVolumeUVHigh.md). Fix any momentum band of positive width and any finite log-volume threshold $c$. There is **one** normalized scale packet $f$ in the band with the following property.

Choose any affine drift $r(b)=sb$, including the ADM value $s=3/4$, and any three log areas $B<A<C$. For all sufficiently large but finite harmonics $n+1$, take $f$ and one balanced pair in that harmonic at $A$. Use this same state at $A$ to calculate the entire orbit, forwards and backwards. Let $p(t)$ be the probability of $G\le c$ along the orbit. Then
$$
 p(B)>p(A)>p(C),\qquad
 \exists\,t\in(B,A),\ s'\in(A,C):\quad p(t)<p(A)<p(s').
$$
By continuity there are log areas $t_-\in(B,A)$ and $t_+\in(A,C)$ with $p(t_-)=p(A)=p(t_+)$. The changes of direction exclude even weak monotonicity. Only one threshold probability repeats. This does not establish a recurrence of the full volume law, any individual measurement record, or the quantum state.

## The two limits have different jobs

* Choose $f$ [away from zero momentum](GowdyVolumeUVSingleBase.lean) with positive initial Fourier density at $c$. This puts $p(A)$ strictly between zero and one.
* With $B,C$ fixed, high-frequency escape makes the two outer inequalities strict. Freeze one such harmonic.
* At **fixed** $n$ the [oscillator ket estimate](GowdyVolumeUVKet.lean) and [swap estimate](GowdyVolumeUVSwap.lean) bound the change relative to the vacuum detector by $C_n |h|$ near $A$. The [same logarithmic term](GowdyVolumeUVTurn.lean) therefore survives. Its positive signed rate gives the inner inequalities. [Continuity](GowdyVolumeUVSingleTurn.lean) gives the two additional equal readings.

The small interval where the logarithmic term dominates can depend on $n$. No uniform energy cap or detector resolution is claimed. The strict inequalities also hold for implementations satisfying the finite phase-rate bound on the chosen packet at $A$. The equality argument uses continuity of the orbit.
