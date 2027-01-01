# One lapse and every flat translation

The single-axis clock construction leaves a question open. Can the same state solve the transverse translation constraints as well? The answer depends on the representation of those translations and on which norm we use for the solution.

## Exact criterion in the original norm

Let $E$ be a real normed space, $k:E\to\mathbb R$ linear and $k(v)=1$. Write $N(p)=e^{-k(p)}$. Take an additive unitary translation action $T$, strongly continuous on each line, and a strongly continuous energy motion $V$. The covariance assumption is

$$
T(x)V(s)=V(e^{k(x)}s)T(x).
$$

[Transverse.lean](Transverse.lean) derives it from `Everywhere.Flow` for all translations with a scalar lapse. For the axial action $U(t)=T(tv)$, let $D_v$ and $\eta_v$ be `Lengths.Clear` and `Lengths.left`. The original physical seminorm on tests is $\|\eta_v d\|$. A joint solution is a nonzero linear functional on a dense invariant domain of energy-differentiable tests obeying

$$
\psi(V(s)d)=\psi(d),\qquad
\psi(T(x)d)=e^{k(x)/2}\psi(d).
$$

Theorems `joint_iff` and `axis_criterion` prove the following three statements equivalent.

1. There exists a joint solution on $D_v$ satisfying $|\psi(d)|\le C\|\eta_v d\|$.
2. Some vector fixed by every $T(x)$ with $k(x)=0$ is moved by $V$.
3. Some test in every $D_w$ with $k(w)=1$ has $\eta_v d\ne0$.

The forward implication also holds on any smaller test domain inside $D_v$. The Riesz representative must be fixed by transverse translations. An energy-fixed representative annihilates the whole range of the limit, so it cannot work. Conversely, restrict the motions to the closed transverse fixed space, solve there and transfer the solution back to the original domain. For the third statement, tilting $v$ by $x\in\ker k$ multiplies the approximating vectors by $T(rx)$ as $r\to-\infty$. A convergent isometric orbit is constant. Thus wherever both limits exist they coincide, and existence on both axes requires invariance under that tilt.

## Three outcomes in three spatial dimensions

[TransverseExample.lean](TransverseExample.lean) obtains a concrete affine pair from `Horizon.particle` with one rapidity coordinate and constant mass factor one. On the initial test functions $U(t)f(u)=f(u+t)$ and $V(s)f(u)=e^{-is e^u}f(u)$. No existence of a moving representation is left as a hypothesis of `Regular.twins_exist` or `Regular.example_exists`.

* The extension $T(t,a)=U(t)$ has a bounded joint solution.
* The extension $T(t,a)=e^{ia_1}U(t)$ agrees exactly on the same axis. A transverse translation acts as minus the identity and forces every invariant linear functional to vanish, including any unbounded candidate.
* The model in [TransverseRegular.lean](TransverseRegular.lean) acts on a closed span in $L^2(\mathbb R^2,J)$ by $(T(t,a)f)(x)=U(t)f(x+a)$. Here there is no nonzero transverse fixed vector. No joint functional is bounded in the axial norm, even after restricting the domain. Nevertheless a nonzero group-averaged solution and a positive physical inner product exist.

[TransverseAverage.lean](TransverseAverage.lean) gives a general sufficient test. For a transverse group with right-invariant measure, one absolutely integrable matrix coefficient $a\mapsto \langle z,T(e(a))\eta_v d\rangle$ with nonzero integral yields a joint solution on a dense invariant domain. Here $e$ is an additive map onto $\ker k$, and $d\in D_v$. The domain includes all energy differences of energy-differentiable tests and all energy-fixed vectors. A nonzero averaged self-overlap on a group of infinite measure gives an unbounded functional in the axial norm.

## The new inner product

In the third model set $p(x)=\max(1-\|x\|,0)$, using the sup norm on the transverse plane. Let $R$ be the original solution range of the internal pair $(U,V)$. Restrict to tests for which $\eta_v d=\sum_j p(\cdot+a_j)z_j$ with $z_j\in R$. [TransverseMetric.lean](TransverseMetric.lean) proves that $Fd=\sum_j z_j$ is well-defined, nonzero as a map, and onto $R$. On this dense invariant domain,

$$
\int_{\mathbb R^2}\!\langle\eta_v d,T(0,a)\eta_v d'\rangle\,da
  = c\langle Fd,Fd'\rangle,\qquad
c=\int_{\mathbb R^2}\!\int_{\mathbb R^2} p(x)p(x+a)\,dx\,da>0 .
$$

The normalized form is positive semidefinite. Its null quotient is linearly equivalent to $R$ with the displayed inner product, before completion. The theorem proves both the quotient map and the integral identity. There is a cost to using the axial limit first. Each test with $Fd\ne0$ fails to have a strong limit on at least one other normalized axis. Otherwise its transverse self-overlap would be a nonzero integrable constant on an infinite plane.

## What the clock result says

The new domain carries the existing `Bare.Tells` and pairwise `Jointly.OneTime` conclusion for every joint functional on it. For a finite family of questions with at least two vectors each, `Chance.Sure` means there is one perturbation direction for which every starting family has at most countably many exceptional real parameters. The reconstruction uses the project's hypotheses on readings and their overlaps. It gives affine time with a common nonzero rate for compatible pairs. The clock questions are kinematic. Descent of those observables to the new quotient remains open.

Every translate of this exponential lapse is a scalar multiple of it. Only one independent lapse has been imposed. The theorem `one_rate` shows why imposing two different single-lapse multipliers separately on the same functional fails. A larger constraint group could have a different joint transformation law. The construction leaves open independent local lapses, a dynamical spatial metric, admissibility of this unbounded lapse under gravitational boundary conditions, and the Hamiltonian constraint algebra of gravity.
