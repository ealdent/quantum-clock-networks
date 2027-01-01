# When two clocks determine a spacetime

[Study 26](README.md) · [One line](CausalLine.md) · [The compatibility test](Square.md) · [Reading a separation](Ruler.md) · [Matter](Matter.md) · [Curvature](Curvature.md)

There are two orders here. A displacement that takes every right wedge **inside itself** points toward the right. A displacement whose generator is **nonnegative** points toward the future. Confusing the two would turn space into time.

## What we start with

Assume the two opposite, proper standard inclusions of [Square](Square.md) in the same vacuum representation, and any one of the equivalent compatibility tests there. In particular the two groups commute by that theorem. Let
$$
T(u,v)=U(u)V(v)=e^{i(uP-vQ)},\qquad
W(u,v)=T(u,v)M T(u,v)^* .
$$
All $u,v$ are real. We have a representation of the additive plane with a distinguished algebra at each label, as yet without a metric. The state supplies the modular group $D_s$ of the origin with its fixed normalization. It sends the labels to $(e^s u,e^{-s}v)$.

This is the construction of a two-dimensional Borchers triple and its wedge net, using inclusions to find its generators. Related constructions include [Bischoff and Tanimoto, especially §§4–5](https://arxiv.org/pdf/1305.2171#page=30). What must be proved here is that the orders **determine** the geometry, including their converses, and that the recovered region algebras have enough states.

## The two exact cones

1. $W(u,v)\subseteq W(a,b)$ **iff** $u\ge a$ and $v\ge b$.
2. The generator of $h\mapsto T(hu,hv)$ is nonnegative **iff** $u\ge0$ and $v\le0$.

For the first claim translate to the origin. The set $C$ of inward displacements is an additive semigroup containing the positive quadrant by the inclusions. It is closed because the group is strongly continuous and $M$ strongly closed. It is invariant under all the indicated modular scalings. If any $u<0$ were possible, scale until $ru<-1$ and $v/r$ arbitrarily small. Add positive first coordinates and take the limit to obtain $(-1,0)\in C$. This contradicts properness of $U(1)\cdot M$. The other axis works the same way. In particular **different labels never describe the same wedge**, and the unitary representation is faithful.

For the second, in the joint spectrum the pairs $(p,q)$ have $p,q\ge0$, some $p>0$, some $q>0$. The spectrum is invariant under $(rp,q/r)$. Thus $up-vq\ge0$ throughout precisely for the stated signs. If a sign is wrong the generator is unbounded below by the same scaling. The zero vector is fixed as a coordinate origin by both actions, and the vacuum ray is the only joint invariant ray by [mixing on a single line](CausalLine.md).

Choose coordinates
$$
u=t+x,\quad v=x-t,\qquad H=P+Q,\quad K=P-Q .
$$
Now $T=e^{i(tH+xK)}$ with this convention for the sign of spatial momentum. The inward cone is $x\ge |t|$, the future cone $t\ge|x|$. The modular scalings act as Lorentz boosts. The postulate giving the future its *physical* meaning is positive energy. The algebraic data supply a preferred cone of bounded-below generators even without calling it a causal future.

## Local operations

For $a<c,\ b<d$, define
$$
\mathcal A((a,c)\times(b,d))=W(a,b)\cap W(c,d)' .
$$
This is an algebra for a diamond in $(t,x)$. Larger rectangles contain the algebras of smaller ones. If one rectangle lies entirely to the right of the other (both coordinate intervals to the right), the two algebras commute. The proof uses the first cone twice. Translations and boosts act covariantly. Conjugation by the modular conjugation of $M$ takes $W(u,v)$ to $W(-u,-v)'$, giving the reflected rectangles.

The vacuum separates these algebras by restriction. It is also cyclic. Already
$$
W(a,b)\cap W(c,b)'\ \subseteq\ \mathcal A((a,c)\times(b,d))
$$
has cyclic vacuum by standardness of the first inclusion and translation and dilation covariance. The second null edge works as well. Hence each open diamond supports a dense set of vectors of the form $X\Omega$. This statement about local preparation allows postselection with potentially tiny probability. It says nothing about deterministic remote control. Spacelike commutation precludes signalling by a local unitary or any unconditioned local trace-preserving operation.

## A time reading independent of the probe

For an interior future displacement write $a=u>0,\ b=-v>0$. Take **any** excitation of finite positive means $p,q$ for the null generators. Compact joint spectral cutoffs away from the vacuum provide such vectors. Minimize its mean generator over the boosts of the displacement,
$$
\min_{r>0}\{arp+bq/r\}=2\sqrt{abpq},\qquad
r=\sqrt{bq/(ap)}.
$$
Divide by the minimum for the reference $(a,b)=(1,1)$ using the same state. The result is
$$
\boxed{\tau=\sqrt{ab}=\sqrt{t^2-x^2}.}
$$
No sharp mass or particle model is required. This is also the unique boost-invariant duration on the interior cone that is homogeneous on the reference ray with unit normalization. A boost can always make the two positive arguments equal. On a nonzero null direction the corresponding infimum is zero. These are spectral readings. [A second method](Ruler.md) uses only state comparisons on algebras.

For a broken future path with null increments $(a_i,b_i)\ge0$, let $\tau_{\rm straight}$ refer to its total displacement. The exact path deficit is
$$
\tau_{\rm straight}^2-\left(\sum_i\sqrt{a_i b_i}\right)^2
=\tfrac12\sum_{i,j}(\sqrt{a_i b_j}-\sqrt{a_j b_i})^2 .
$$
The straight path maximizes elapsed time. Equality requires $a_i b_j=a_j b_i$ for every pair, including the null cases. This is the usual twin effect, derived here as a property of the two orders and their normalization. To apply it to a material clock along a path one still needs a model showing that it tracks this functional.

## Choices that remain

* One pair of standard half-sided inclusions of the required orientation **plus compatibility** is a substantial input. A generic state with two small subsystems does not supply it. Separate success leaves room for [a curved model](Curvature.md).
* Each inclusion sets a unit on its own null axis. Changing the two positive units amounts to a boost and an overall scale. Without an external scale the answer is in clock units. No rest frame in the interior is uniquely privileged by the vacuum.
* The reconstructed parameters are spectral and algebraic. The derivation uses the real numbers, complex amplitudes, a chosen observable algebra and regularity in an infinite system. It does not use an initial time, a lattice of instants or an assumed spacetime manifold. It gives neither the dimension of our universe nor a proof of the experience of passage.

[BoostCone](formal/BoostCone.lean), [NullAxes](formal/NullAxes.lean), [PositiveCone](formal/PositiveCone.lean) and [Cells](formal/Cells.lean) check the cone, label, localization and cyclicity arguments with the indicated closure, group, spectrum and density inputs. [ProperTime](formal/ProperTime.lean) and [TwinClock](formal/TwinClock.lean) check the variational reading, uniqueness and the deficit identity. Strong-operator closure, modular conjugation and the joint spectral theorem are used in writing.

## What survives reversal?

There is a precise ambiguity if the two sets of probes and the complex convention are allowed to change together. Map the representation to its conjugate by an antiunitary $C$, conjugate both families of probes and interchange their roles as the positive and negative tests. The modular operators conjugate, but $i$ changes sign, so the filter and its inverse exchange. The same squared commutator data and coverage pass. Now $P_{\rm new}=CQC^{-1}$ and $Q_{\rm new}=CPC^{-1}$. Thus
$$T_{\rm new}(t,x)=C T(-t,x) C^{-1}.$$
The two orders in the compatibility test exchange, and the proper durations agree. Probabilities also agree under the stated relabeling. An identified complex reference or a physical designation of the two test families constrains that relabeling. This ambiguity does not reverse the positivity inequality inside one fixed calibration.
