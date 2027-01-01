# How reliable must a reading be to compose?

[Study 26](README.md) · [Exact finite readings](MixQuantum.md) · [The operations being predicted](MixControl.md)

A clock reading could be slightly wrong under each operation. Could it still tell us which changes go together? The answer has two sharp thresholds. Only the first requires composition.

* **Above $3/4$ for a whole group of devices**, the predicted labels necessarily compose exactly. In particular each device induces a permutation. At $3/4$ the conclusion can fail even on one qubit.
* **Above $1/2$ throughout a connected family of settings**, the predicted label for any fixed input cannot change at all. At $1/2$ it can change.

These apply to a prediction about each complete operation **without** a measurement inserted inside it. Intermediate measurements may change the statistics. A promise only about individual generators gives no such guarantee for all products.

## What must work

Give each label $i$ a nonempty sharp subspace with projection $P_i$, mutually orthogonal across labels. For each available unitary $U$ specify an output label $f_U(i)$ that works for **every** unit vector $x$ in that input subspace with

$$
 \|P_{f_U(i)} Ux\|^2>p .
$$

Unused space is harmless. A single preferred input per label does not suffice for the first proof. No group law for $f$ is assumed. For the second proof one can even fix a single input and ask just about its predictions across the settings.

## Why three quarters?

Use the real part of the inner product. Success above $3/4$ gives a unit vector in the predicted space with overlap above $\sqrt3/2$, by normalizing the projection. Given $U,V,x$, take $y$ in the predicted space of $U$, close to $Ux$. Put $w=VUx$ and $b=Vy$. Choose $z$ in the space predicted by applying the two label rules, close to $b$. Choose $r$ in the space predicted directly for $VU$, close to $w$.

Each of the pairs $(z,b),(b,w),(w,r)$ has overlap above $\sqrt3/2$. Three angles strictly under $30^\circ$ cannot add up to $90^\circ$. The Lean proof uses only squared norms. Nonnegativity of $\|w+z-\sqrt3 b\|^2$ gives $\langle w,z\rangle>1/2$. If $z$ and $r$ were orthogonal, $\|2w-z-\sqrt3 r\|^2$ would be negative. Hence

$$
 f_{VU}(i)=f_V(f_U(i)).
$$

The identity fixes all labels, so the inverse induces the inverse prediction. If there are $m$ labels and an operation has an available $m!$-th root, that operation must fix every predicted label. The permutation of the root raised to $m!$ is the identity. This last argument needs no setting varied through an interval.

**Sharp example.** Use the group of three planar rotations by multiples of $120^\circ$, acting complex linearly in the two-dimensional computational basis. The identity predicts no change. Both other elements predict a flip with probability $\sin^2(120^\circ)=3/4$ for either input. Two flips predict no change, but the square of the first rotation is the second rotation and predicts a flip. Every group element has a square root in the group. This example also works for any proposed smaller threshold.

## Why one half?

For a fixed input let the output vector depend continuously on a connected parameter space. If one label always has probability above half, its region is open. Its complement is also open, since no other sharp label can share that majority. Hence only one label occurs. There is no continuity assumption on the guesses. The parameter may range over ways of wiring a device, without interpreting it as time.

In the full family of two-dimensional rotations, choose a more likely output label at each angle. The choices at zero and a quarter turn are opposite. A rotation by $45^\circ$ gives a tie on either input. The weak bound of half allows this.

## Limits and verification

The result tests a reading required to predict **every** allowed operation. It leaves room for a distinguished clock operation that the resident can interrupt. It also leaves open why a device is used. No comparison here establishes that a time coordinate exists before the operations are specified.

* Lean checks the [overlap bounds](formal/PredictAngle.lean), [composition and root rule](formal/PredictRule.lean), [passage from sharp probabilities](formal/PredictBorn.lean) and [connected settings](formal/PredictContinuous.lean).
* The [complex qubit](formal/PredictQubit.lean), [rotation group](formal/PredictThird.lean), [exact three-quarter example](formal/PredictLimit.lean) and [one-half example](formal/PredictHalf.lean) include the boundary probabilities. The general proofs use real inner products and isometries, covering the underlying real geometry of complex Hilbert spaces.
