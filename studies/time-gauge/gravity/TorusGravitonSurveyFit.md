# Two-resolution survey decoder

In `ADM.Quantum.Osgood.Pair.Survey`, the theorem
`fit hU hne hg hJ hF hsep : Nonempty (Fit U g J F)` gives one reader
and one positive radius schedule for every target accuracy. The set
$U$ is compact and nonempty, and $g$, each $J_m$, and $F$ are continuous
on $U$.

At fixed $m$, restrict $U^2$ to pairs with scalar gap at most
$2/\sqrt{m+1}$. Among those with equal $g$, the target distance has a
maximum $M_m$ by compactness. The diagonal ensures this set is nonempty.
The hypothesis `hsep` implies $M_m \to 0$. Applying `compact_modulus` to
the positive part of the target distance minus $M_m$ gives a radius
$\delta_m>0$ such that a $g$-distance below $2\delta_m$ on the restricted
set bounds the target distance by $M_m+1/(m+1)$.

For `d : Fit U g J F`, `d.read m y z` always belongs to $U$ by `d.mem`.
The constructed reader chooses a scene fitting both strict tolerances
`d.radius m` and $1/\sqrt{m+1}$ if possible, with a fixed fallback in $U$.
When the true scene fits, the triangle inequalities give the two pair
bounds above. Thus `d.accurate ε hε` applies eventually, uniformly over
all such scenes and observations. The result assumes separation and
makes no measurability or model-specific claim.
