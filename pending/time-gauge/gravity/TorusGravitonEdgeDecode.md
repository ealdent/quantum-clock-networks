# Recovering parameters from the 24 edge channels

The two modules use `ADM.Quantum.Osgood.Pair.Edge` and the existing
four-frequency identification proof. Write $p=(k,x,t)$ and let $S(p)$
be its real signature. A launch point has $x=t$.

## What the channels determine

`signature_iff` proves that for nonzero $k$ and $k'$, equal signatures
mean either equal triples or two launch points. This includes both signs
of the first parameter.

`read K r` fixes a minimizer of the maximum channel discrepancy on a
nonempty compact calibration set $K$ avoiding $k=0$. Its default value
outside those hypotheses is zero. For every $p$ in the valid set,
`read_bound` proves

$$
d(S(\mathrm{read}(K,r)), S(p)) \le 2 d(r,S(p)).
$$

The same choice works for every target and precision. It need only be
evaluated on finitely many records for each finite measurement. The proof
does not give a computable minimizer or a measurable selector on all
possible real inputs.

`calibrate_on` converts sufficiently small error in each channel to
arbitrarily small error in a continuous report $F$. The true parameters
can range over any compact subset $L$ of $K$. The required compatibility
is equality of $F$ at indistinguishable launch points, one in $K$ and
one in $L$. Thus $t-x$ is available even at launch. By `triple_on`, when
$L$ avoids launch the full triple is uniformly recoverable in the maximum
metric even if the search set includes launch. The modulus follows from
compact separation and need not be Lipschitz.

## Why merely excluding launch can fail

In `TorusGravitonEdgeDecodeClosure`, let $K$ be the compact closure of
an arbitrary true set $L$, again avoiding zero first parameter. For $F$
continuous on $K$, `robust_iff` gives the exact criterion for uniform
recovery with arbitrary bounded channel errors. All launch points in
the **closure** must have the same report. Necessity allows the entire
decoder to vary with tolerance. An exact launch signature is compatible
with arbitrarily small errors along every approach to that launch point.
Sufficiency uses the one fixed decoder above.

For finite random outcomes, `launch_constant` gives the common-law
obstruction at launch. `launch_limit` proves the stronger closure
obstruction when each fixed experiment has probabilities continuous
on $K$ and the same law at all launch points. Uniform failure bounded
strictly below one half at each tolerance on $L$ forces $F$ constant
on all launch limits. For the proof, an error at least $e$ at a limit
point is still an error at least $e/2$ nearby. The finite sum over
those outcomes passes to the limit by continuity. Two disjoint success
intervals under one law then cannot each have probability above one
half. The alphabet, experiment and positive margin may all depend on
the requested tolerance. This is conditional on the continuity and
common-law hypotheses. The deterministic signature alone imposes no
restriction on measurements of additional degrees of freedom.
