# Symmetry obstructions for metric waves

All results are in `Wheeler.Positivity`. Let $J$ be a complex-linear map
from the common test domain to any complex inner product space. The
induced form may have null vectors. Symmetry means that an operator
can be moved between the two arguments of this form on every test pair.

## Normal operator and real volume

[MetricPositivity](MetricPositivity.lean) defines `atom x v` as the actual
function $q\mapsto x(q,v)$ and `mult x v` as multiplication by it. For the
Wheeler normal $H=-K+U$ and a volume atom $v$ satisfying
$\Gamma_1(v,v)=-3v/8$ at every configuration, the commutator with the
multiplier $M$ kills the constant wave and sends the volume wave to
$3v/4$. The potential cancels.

[MetricOrdering](MetricOrdering.lean) also permits $H+\beta E$ for every
real $\beta$, provided $E$ is a first-order polynomial rule descending to
functions and $E v=r v$ for real $r$. For metric dilation take $r=3/2$.
Writing $C=[H+\beta E,M]$ and $c=\beta r$ gives
$C1=cv$ and $Cv=3v/4+cv^2$.

[MetricForm](MetricForm.lean) proves that if the corrected normal and the
multiplier are symmetric, then $Jv=0$. Their commutator is skew-symmetric.
For $c=0$, test against $(v,v)$. Otherwise $(1,1)$ first gives zero
overlap of the constant and volume vectors, and $(1,v)$ then gives zero
volume norm. A single configuration with nonzero volume excludes an
injective realization.

## Spatial operators alone

Assume additive smeared volumes $V[f]$ on the three-torus with
$D_X V[f]=i V[X(f)]$. Symmetric spatial generators force **every**
$J V[f]$ to vanish. If $g$ is constant along coordinate $i$, its wave
is orthogonal to every transported wave in that direction. These span
the smearings because
$f=(f\cos x_i)\partial_i\sin x_i-(f\sin x_i)\partial_i\cos x_i$.
Thus the sine and cosine in a transverse coordinate have null waves.
The kernel is stable under symmetric operators. Transporting those two
null waves generates all smearings.

Both obstructions concern the specified common domain. They leave open
a physical inner product on a different space of solutions or on a
quotient. Applying them to geometric data requires verifying the displayed
contraction or transport identities for those data.
