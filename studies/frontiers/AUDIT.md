# Can we test the switches without changing the clock experiment?

**Yes, by checking some runs and playing the game on the others.** This variation needs an independent way to pick the test. It needs no extra quantum registers to store check flags. In contrast to [checking every run](FILTERS.md), it leaves the switch inputs on game trials completely untouched.

The supplier prepares both switches and the entire input. It can even entangle them. Only then does a trusted independent random choice decide which of two tests to use.

* **Check.** Each person tests their switch for the uniform superposition of labels. Pass only if both checks succeed. Write $f$ for this probability.
* **Play.** Skip both checks. Use the switches to control the clocks and all their links and play the [guessing game](DECISION.md). Write $p$ for the chance of winning. The switches need not even be uniformly distributed.

The two probabilities refer to the **same preparation**. If the supplier knows the test in advance, it can prepare different inputs. An average of preparations with the same independent test selection is fine. Any inference from a finite sample needs its own statistical assumptions.

## Eight choices each

Choose each test half the time. An arbitrary stationary input can score at most **74.21%** on average under the specified wiring. With independently prepared uniform superpositions, our proposed input passes the check with certainty. The eight-choice Bell example with 176 repetitions of four comparisons predicts about **99.991%** across the two tests. This number uses the numerical count distribution in the guessing game. The [stationary upper bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.eight) is exact in Lean.

## The whole tradeoff

Let $s$ be the number of labels at each site. Use $c=(2s-1)/s^2$ when all paths are controlled. With at most $k$ [uncontrolled phases](OUTSIDE.md) use $c=1-(\max(s-k,0)/s)^2$. For $a>0$, $b\ge 0$, $ab\ge c$ the [weighted bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.audit) and its [extension to hidden systems](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.audit_outside) give

$$
 (1+b)p + (1+a)f \le (1+a)(1+b).
$$

In particular $a=b=\sqrt c$ gives $(p+f)/2\le(1+\sqrt c)/2$ when $c>0$. Once the check passes with certainty we recover $p\le c$ by taking $a$ down to zero and $b=c/a$ when $c>0$. One can also apply the check directly in this case.

## How can one test limit a different test?

Call the joint check projector $P$, the effect for winning the unfiltered game $W$, and the initial state $R$. Pull the winning event back through the physical gates. This describes the same experiment with one positive operator $0\le W\le I$. On the projected branch $PRP$ the registers are independent, so $q=\operatorname{tr}(WPRP)\le cf$. This calculation never assumes that the input for the unfiltered game passes the check.

For real $u,v$, put $S(u,v)=(uP-vI)R(uP-vI)$. Both of these quantities are nonnegative

$$
 \operatorname{tr}(W S(1+a,a(1+b))),\qquad
 a(1+a)\operatorname{tr}((I-W)S(1,1+b)).
$$

Add them. The terms involving $PR+RP$ under $W$ cancel. Replace $q$ by its upper bound $abf$. What remains is $a(1+b)$ times the slack in the weighted inequality. The [proof](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.trade) works for zero check probability as well.

## When is the bound sharp?

For the fully controlled case every supporting line $ab=c$ [is attained](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.Example.sharp) across prediction rules. Let the answer always be yes. Predict yes only when at least one label is zero. That picks exactly one winning label pair per difference. Use amplitude $1+a$ on those pairs and $a$ on the rest, then normalize. Both switches have zero energy. The rest of the device can be a single stationary level.

This example has biased labels. It proves optimality with only the stated score constraint, leaving open tighter bounds for a particular detector, a specified prediction table or observed uniform label frequencies. The bound against hidden phases is an upper bound here.

Uncertainty bounds of this kind are established. See [Miyadera and Imai, Theorem 3](https://arxiv.org/pdf/0707.4450) for a sum of probabilities and [Bosyk and colleagues](https://arxiv.org/abs/1406.3537) for mixed states and general measurements. The result here applies that geometry to an internal register and a stationary guessing limit. It does not require an assumption of collapse at any particular time.

[105 matrix checks](../../explainer/index.html#check/time/check_clock_audit) · [Catch an imitation](SIX_INPUTS.md) · [What a stationary source can explain](INSIDE.md)

## Lean proofs
* [Compute the two positive auxiliary inputs](../../explainer/index.html#source/studies/formal/ClockInterveneAuditResidual.lean)
* [Prove the weighted probability inequality](../../explainer/index.html#source/studies/formal/ClockInterveneAuditTrade.lean)
* [Identify the actual game effect](../../explainer/index.html#source/studies/formal/ClockInterveneAuditEvent.lean)
* [Count wins with and without uncontrolled phases](../../explainer/index.html#source/studies/formal/ClockInterveneAuditScore.lean)
* [Choose a rule with one winner per diagonal](../../explainer/index.html#source/studies/formal/ClockInterveneAuditAxes.lean)
* [Attain all supporting lines](../../explainer/index.html#source/studies/formal/ClockInterveneAuditOptimal.lean)
