# Blind inversion of the six vacuum signatures

Import `TorusGravitonSurveyInverse` in
`ADM.Quantum.Osgood.Pair.Survey`. Write $p=(k,x,t)$ and
$u=k(e^{-x}-e^{-t})$. The carrier $Z$ is allowed to be any unit
complex number. The first five disk inputs are
$\tanh(x)Z e^{-2i a u}$ at offsets $a=0,1,2,\sqrt2,2\sqrt2$.
The sixth is $\tanh(x)Z^2$. The observed signatures apply the same
real disk transformation $m_{\tanh(t)}$ to each input.

For $k\ne0$, $x\ne0$ and $x\ne t$, `identify_regular` recovers
the entire scene, including the nuisance carrier, from signature
equality. Only one of the two scenes needs these nondegeneracy
hypotheses. The other needs a unit carrier.

1. If both three-point progressions degenerate then
   $-2u$ and $-2\sqrt2 u$ are integer multiples of $\pi$.
   Integer descent on $m^2=2n^2$ forces $u=0$, impossible here.
   Thus `circle` fixes $\tanh(t)$ and hence $t$.
2. Invert the common disk transformation. Its zero-offset input
   is nonzero. The ratio of doubled to single carrier yields $Z$,
   then the zero-offset input fixes the signed $\tanh(x)$.
3. Recover both $e^{-2iu}$ and $e^{-2i\sqrt2u}$. Applying the
   same nonresonance result to a difference fixes the signed lag
   globally. Division by $e^{-x}-e^{-t}$ fixes $k$.

For two nonzero rates and unit carriers, `inverse` confines any
ambiguity to equal parameters, two launch points $x=t$, or two
starts at $x=0$ with the same final $t$. At a common carrier index
$n$, `scene_signature_iff` proves precisely this equivalence for
the physical carriers $Z=e^{-2i n^4 u}$. At launch $Z=1$ and the
signature vanishes. At $x=0$ all six samples equal $-\tanh(t)$.
For arbitrary free carriers the launch implication need only hold
in the necessary direction.

`signature_continuous` holds on all unit-carrier scenes. The proof
gives no global noise margin over an unbounded parameter range.
It concerns the six signature values. Their extraction from a
quantum state is a separate measurement result.
