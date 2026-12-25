# Which collapse could the observer distinguish?

Apply the [general collapse test](../collapse/README.md) to the actual [three- and four-symbol observer](Pointer.md). The numerical examples use $g=4,d=3$ and a single excitation. The task is one-sample discrimination of two specified candidate states with equal prior probabilities. A successful guess is not a proof of fundamental collapse. Unknown mixing, additional degrees of freedom and different prior probabilities can change the inference.

| What is compared to the coherent state? | Pointer letter alone | Best exterior test that also reports the letter without error on sharp calibrations | Best unrestricted exterior test |
|---|---:|---:|---:|
| Projection separating A from the lower-mass sectors B and C | 50% | 50% | 50% |
| Projection separating capture C from A and B | 50% | 65% | 65% |
| Projection onto the memory letters, three-symbol example | 50% | 50% | $2/3$ |
| Projection onto the memory letters, four-symbol example | 50% | 50% | $5/8$ |

These are three different comparisons. We compare a state with its own nonselective projection in the specified basis. We do not substitute a favorable outcome for the full distribution. All these states respect the bare energy shell. They need not all respect the stronger $K$ constraint. The calculation explicitly allows this possible difference as the signature under test.

## Same probabilities, different tests

**Letter alone.** All these projectors commute with the label projectors or act on other factors. The letter probabilities cannot change.

**High and low mass.** Removing the A cross blocks does what the exterior partial trace already does. No exterior procedure, however destructive, distinguishes these two candidates.

**Capture.** At each letter the off-diagonal entry between B and C in [equation (4)](README.md) has magnitude $h/2=3/10$. The positive spectral projector of the difference between coherent and dephased states, chosen separately in each letter block, gives that probability difference. The letter need never be mixed with another. A general exterior test cannot improve on the value either. The total B and C masses are $1/2$ and $9/50$, and their geometric mean is $3/10$. The general upper bound therefore agrees with this explicit test. Equal prior success is $(1+3/10)/2=13/20$. This probes a superposition between the free packet and stored energy. It requires a different physical capability from recording a simple click.

**Pointer.** Each example of size $n$ has exactly one pair of different memory letters connected by coherent blocks. The probability of each letter of that pair is $p=1/n$. The other letters contribute no signal. For the two letters, the corresponding carrier states have the same high-energy hole probability $f^2/2$ and the same low-energy hole probability $1-f^2/2$. Both use identical hole vectors within each mass. After the hole is traced out, the surviving off-diagonal block is a direct sum of two rank-one matrices with singular values $pf^2/2$ and $p(1-f^2/2)$. Its trace norm is exactly $p$.

The best probability difference with a total pointer calibration error budget $e$ therefore follows from the coincident upper and lower envelopes of [the general test, equation (5)](../collapse/README.md), here applied to the two letters:

$$
D_e=\begin{cases}
\sqrt{e(2p-e)},&0\le e\le p,\\
p,&e\ge p.
\end{cases}
$$

The other letters are distinguishable separately. This expression counts all trials. If $e=0$ the observer can only guess. At $e=p$ the best success is $(1+p)/2$. For the square, full interference access costs at least 25% calibration error, giving best success 62.5%. This error counts mistakes when identifying a **specified sharp letter on calibration states**. It is not an assertion that a hidden definite letter changed on a particular interfering trial. It is also a different definition of error from failure of the $K$ constraint. The agreement of these particular numbers is not part of the general formula.

A collapse might instead be postulated in a different physical basis, on a different subsystem, or with different probabilities. Each change would alter the test. A communicated external record is an additional system. A physical collapse process with an assigned frequency or onset is an additional law.

[check.py](check.py) constructs the spectral projectors on the visible blocks with exact complex arithmetic, checks positivity via idempotence and the explicit Hermitian forms, and verifies the distinguishing advantages. [Square.lean](Square.lean) computes the scaled stationary vectors, their memory marginal, the projected probabilities, sector populations and all exterior overlaps of the four-symbol example in the Lean kernel using integer pairs.
