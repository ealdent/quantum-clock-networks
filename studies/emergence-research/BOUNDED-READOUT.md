# Making the hidden rotation visible with bounded energies

In the resonant clock of [REUSE-HORIZON, section 5](REUSE-HORIZON.md#5-exact-phases-and-bounded-energy-with-one-final-return-question), the probabilities of the ordinary answers miss a growing rotation inside the outcome space. A return measurement can see it. Here is how to see it using **only ordinary measurements**, without any high energies, for **every** feedback partition.

**Result.** In [the sharp horizon theorem](REUSE-HORIZON.md#1-claim-and-experiment) the lower bound
$$
                     c\min(1,\varepsilon R^2 L^2)
$$
holds with at most four levels, the unique ground prepared, and every excited energy in $[1/2,3]$. All future measurements can be ordinary questions. The calibration may still use the return projection anywhere on a bounded run. As before $N\ge2$ and $R$ is larger than an absolute constant. The construction uses at most one feedback bit per selected group, the product of specified relative signs. It applies even if the groups of short blocks are concentrated at the *end* of the policy.

## 1. One detuning

Take even $M\ge32$ of order $R$ with $4\pi(M+1)\le R$. Use the four-level clock of [section 3](REUSE-HORIZON.md#3-a-four-level-clock-and-the-phase-calculation) with the single change
$$
   \ell=2M+1+\lambda,\qquad \lambda=\frac{\gamma}{\sqrt L},
   \qquad 0<\gamma<\tfrac14 .
$$
Here $\ell$ may be noninteger. Only $z$ is affected. The unperturbed resonance will mean $\lambda=0$ and the uncoupled experiment will mean $\theta=0$.

The calibration proof uses no integrality of $\ell$, so it still gives $C_{\rm cal}\theta^2/M^2$. We can use the three-level construction for $L\le C\sqrt N$, where $C$ can be any fixed sufficiently large absolute constant. Hence assume the opposite inequality for the rest. Keep
$$
                   m_*=\lceil L/8\rceil
$$
settings at the end to read the rotation. Removing these settings and the first question loses at most $m_*+1$ in the sum of square roots of block lengths. The grouping argument in [section 4](REUSE-HORIZON.md#4-arbitrary-blocks-with-ordinary-observations) therefore still gives $c_1 L\le K=\sum \sqrt k\le L$. Perform the paired active settings of [section 5](REUSE-HORIZON.md#5-exact-phases-and-bounded-energy-with-one-final-return-question) and the corrections. No terminal return test will be used.

## 2. Keeping the actual dates bounded

Write $s$ for a planned phase increment, meaning a physical increment of $s/\Delta$. Before readout, the planned increments have absolute value at most $\pi$. Their absolute sum on every branch is at most $C_2 K$. Indeed a group uses $k t/M$ in first increments, $kw$ in second increments, and at most $\pi$ in correction. This also bounds the sum of the **per-step maxima** of the planned magnitudes, over possible histories at that step.

Start at phase zero. Keep the actual phase in $[-2\pi,2\pi]$. When adding $s$ would exit it, subtract $2\pi$ in the direction of the exit. Call the implemented increment $v$. It differs from $s$ by an integer multiple of $2\pi$. Immediately after a wrap the phase has magnitude at most $\pi$. It takes at least $\pi$ in total planned movement for the next wrap, charging movements through and including that next wrap. The first one costs even more. Thus on each path
$$
              \sum |v|\le 3\sum |s|,\qquad
              \sum v^2\le C_3 K,\qquad
              \Big|\sum_{\rm any\ interval} v\Big|\le4\pi .                           \tag{1}
$$
Only the last energy sees the difference between $s$ and $v$. Even with detuning, the derivative bounds of [equation (3)](REUSE-HORIZON.md#3-a-four-level-clock-and-the-phase-calculation) use $|\sin(v/2)|=|\sin(s/2)|$, independent of the last phase. The phase rule and the future readout dates are determined by earlier **choices** of settings. They need no additional feedback from within a block. A common translation puts all physical dates in $[0,R]$.

## 3. Why the active experiment survives the detuning

At $\theta=0$ all transition matrices are diagonal. The upper amplitudes $\alpha_r$ are independent of $\lambda$. The lower ones at each implemented increment are
$$
        \beta^{\lambda}_r=(Z e^{i\lambda v}+r e^{iw})/2,\qquad
        Z=e^{i(2M+1)v},\quad w=(M+1)v.
$$
All entries here include the factors from the probability of each relative answer. The key cancellation is exact,
$$
 \sum_{r=\pm1}\overline{\beta^0_r}\,e^{-i\lambda v/2}\beta^\lambda_r
                      =\cos(\lambda v/2).                                            \tag{2}
$$
Both two-vectors have squared norm one. Consider any remaining part of the adaptive tree, starting on the lower coordinate. Stack all lower amplitudes at its leaves, first at resonance, then with the factors $e^{-i\lambda v/2}$ applied step by step in the detuned experiment. At any node where the two incoming amplitudes are $A,B$, the increase in summed squared distance across the two children is
$$
    2\operatorname{Re}(\bar A B)(1-\cos(\lambda v/2))
                \le \frac{\lambda^2 v^2}{8}(|A|^2+|B|^2).
$$
The sums over nodes weighted by $|A|^2$ or $|B|^2$ separately are expectations under normalized path laws. Consequently the pathwise bound (1) gives squared distance at most $C_3\lambda^2 K/4$ for either the tree or any subtree. Undoing the phase factors at the leaves costs at most $2\pi|\lambda|$ in norm by the last part of (1). Thus the actual two stacks have distance
$$
                             \le C_4|\lambda|\sqrt K .                               \tag{3}
$$
This works for a policy with different increments at different nodes. Bounding the cost by adding absolute errors per step would lose the result.

Differentiate at $\theta=0$, with all phase increments fixed. Every term entering the stack of lower coordinates consists of upper propagation, a single off-diagonal derivative, and lower propagation to the end. Only the last part depends on $\lambda$. Equation (3) applies in direct sum over the subtrees after that derivative. The derivative norm at its insertion is at most $C|\sin(s/2)|$. By the per-step maximum bound in section 2 the change of the entire derivative thus has norm at most
$$
                         C_5 K\,|\lambda|\sqrt K\ \le\ C_5\gamma K.                   \tag{4}
$$
At resonance the derivative has norm at least $c_5 K$ by [the exact phase construction](REUSE-HORIZON.md#5-exact-phases-and-bounded-energy-with-one-final-return-question). Fix $\gamma>0$ so small that (4) costs at most half this. The second derivative is still uniformly $O(K^2)$ by the stacked isometry product estimate. There is no dependence on the number of histories. The initial lower population is zero at $\theta=0$ for all $\lambda$. Taylor's theorem therefore gives a lower-coordinate population of at least $c_6\theta^2 K^2$ just before readout whenever $\theta K$ is small enough.

## 4. A rare flip resolves the two coordinates

For the remaining $m_*$ steps, alternate the current phase with one differing by $2\pi$, choosing the sign to stay in $[-2\pi,2\pi]$. Thus $v=\pm 2\pi$. The two excited phases on $e_+,e_-$ are both one. In [the transition matrix](REUSE-HORIZON.md#3-a-four-level-clock-and-the-phase-calculation) this means $A=D=1,F=0$ at **every** coupling. The two coordinates never mix. The first repeats its sign with certainty. The second flips with probability $\sin^2(\pi\lambda)$ per step. The event that at least one sign flips in the readout therefore has rival probability at least
$$
    c_6\theta^2 K^2\,[1-(1-\sin^2(\pi\lambda))^{m_*}]
       \ \ge\ c_6\theta^2 K^2\,(1-e^{-\gamma^2/2}).                                  \tag{5}
$$
Use $\sin(\pi\lambda)\ge 2\lambda$ and $m_*\ge L/8$. The reference sees the physical increment $\pm2\pi(M+b^2)$. Its flip probability per step is $\sin^2(\pi b^2)=O(\theta^4)$. Its event probability is at most $C_7 m_*\theta^4$ by the union bound. Take
$$
                      \theta=c_8\min(M\sqrt\varepsilon,1/L)
$$
with $c_8$ a sufficiently small fixed positive number, chosen after $\gamma$. This makes the reference probability at most half (5), ensures the calibration tolerance, and gives the claimed lower bound since $K\ge c_1L$.

The saturation claim is a constant probability difference. Near-perfect discrimination at full feedback has a separate [bounded-energy construction](REUSE-HORIZON.md#6-bounded-energy-with-ordinary-questions-at-the-two-extremes). Uniform control of the distance between *all pairs* of excited frequencies is not assumed. The preparation gap in this example stays large while two excited frequencies approach one another at growing $R$.


## 5. Checks

[DetuneBudget.Policy.calibrated](ModularTime/DetuneBudget.lean) proves the adaptive lower-coordinate comparison in Lean. Write $t=\lambda v/2$ at a node. The two lower multipliers are $(Z\pm W)/2$ and $(e^{2it}Z\pm W)/2$ with $|Z|=|W|=1$. If $\sum t^2\le q$ and $(\sum t)^2\le z$ along every path, the squared norm of the difference of their two stacks from the same unit input is at most $2q+2z$. [DetuneLocal](ModularTime/DetuneLocal.lean) proves the compensated one-step inequality and [DetuneTree](ModularTime/DetuneTree.lean) defines the full, uncompensated loss including both children at each node. This formalizes the comparison for all finite binary subtrees. The scheduling construction, derivative argument and event bound are written proofs.

[The numerical test](verification/bounded_readout.py) computes the actual four-level projections and sums branch densities by current date and parity. For the groups of $(2,7,25,101)$ pairs repeated six times, $M=32$, $\gamma=0.05$, $\theta K=1$, the resonant and detuned populations were $0.004389205$ and $0.00438818$. The event gap was about $0.00003246$. At $\theta K=0.1$ the gap was $0.0000003271$. These small probabilities illustrate the costs hidden by a rate theorem. The code checks the last event independently using the exact product of the no-flip matrices. It makes no statistical efficiency claim.

