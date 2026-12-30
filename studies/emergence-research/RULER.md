# How much time is fixed by an unordered set of readings?

A clock can come back arbitrarily close to its present reading after a very long time. It can even return exactly. **Neither fact prevents the complete metric orbit from fixing the time scale, up to a change of unit, origin and direction.** What does fail is inferring the elapsed time of a particular occurrence from a recurring reading.

This is a candidate mathematical result about the assumptions needed for chronometry. We have a [Lean proof](ModularTime/Ruler.lean). It makes no claim that a supplied universe has a particular symmetry, that it selects a unique clock or that there is a passage of time.

## 1. What is given?

Take an arbitrary metric space $X$. A proposed clock is a nonconstant continuous map $f:\mathbb R\to X$ satisfying
$$
 d(f(s+h),f(t+h))=d(f(s),f(t))\quad\text{for all }s,t,h .
 \tag{1}
$$
The observer is given readings and their pairwise distances. No dates, order, origin, coordinate basis or group operation on readings are included. Equation (1) requires that the distance for a given interval be independent of where the interval starts. It permits any dependence on the interval, including a wildly nonmonotone one. The real line, the absence of endpoints and the possibility of such a homogeneous parametrization are genuine inputs.

Examples include a density matrix conjugated by a common Hamiltonian with trace distance, a family of yes/no projections with operator norm distance, or a ray orbit with distance $\sqrt{1-|\langle\psi|\phi\rangle|^2}$. For an unbounded Hamiltonian the specified metric continuity needs checking. Strong continuity suffices for the vector orbit. Operator-norm continuity of an infinite-rank projection orbit is a separate matter.

**Theorem.** Let $f,g$ be clocks as above. If $f(\mathbb R)\subseteq g(\mathbb R)$ then for *every* pair $x,y$ with $f(x)=g(y)$ there is $c\ne0$ such that
$$
 \boxed{\quad f(t)=g\big(y+c(t-x)\big)\quad\text{for every real }t.\quad}
 \tag{2}
$$
In particular the two ranges coincide. The result applies equally to an isometric embedding of the first set of readings into the second. Compose $f$ with that embedding. No continuity of the assignment of matching dates is assumed. No speed, derivative, finite dimension, energy spectrum, Hilbert structure, compactness of the closure, or continuity of the inverse date function is required.

With no exact periods, a matched reading has one date in each account, so (2) identifies the correspondence. With a period, the maps agree as in (2), and particular matches can differ by whole cycles. There is no count of elapsed cycles or preferred orientation. In aperiodic recurrent examples the inverse can be discontinuous at **every** point.

### A measurable replacement for continuity

For a map satisfying (1), continuity is equivalent to the following. For every $\epsilon>0$ some Lebesgue-measurable set of dates of positive measure has image of diameter at most $\epsilon$, with strict pairwise distances below $\epsilon$. One implication follows by taking a short interval. In the other direction, Steinhaus's difference-set theorem puts a neighborhood of zero in the differences of those dates. Apply (1). A countable measurable cover by sets of small image diameter at each resolution suffices, since one set must have positive measure. This includes measurable maps into separable metric spaces. [Lean proof and formulation with measurable bins](ModularTime/Readability.lean).

An uncountable discrete collection of mutually orthogonal readings, indexed arbitrarily by real numbers, obeys (1). Every bijection works. It fails this resolution condition. Dropping (1) instead permits an arbitrary nonlinear monotone change of parameter even on a straight line.

## 2. Proof

We give the details because treating a dense orbit as a line in its subspace topology would omit precisely the hard case.

**Local separation.** The periods of $g$ form a closed additive subgroup. If they included arbitrarily small positive numbers they would be dense, hence all of $\mathbb R$. Nonconstancy rules that out. Thus some $d_0>0$ has the property that $|s-t|\le d_0$ and $g(s)=g(t)$ imply $s=t$. Continuity and compactness identify the image of each closed interval of length $d_0$ with the interval itself. There is no such assertion for the whole orbit. [Even.lean](ModularTime/Even.lean)

**Almost all spheres carry no path.** Exclude the countable set of radii $d(g(q),g(0))$ for rational $q$. At any remaining radius the portion of the sphere in one short closed arc is compact and totally disconnected. A connected subset containing two points would have to include the entire intervening subarc, containing a rational parameter. Countably many of the arcs cover the range.

For clarity, a continuous path covered by countably many closed totally disconnected sets is constant. Let $D$ be the closed set of parameters at which the path fails to be locally constant. If $D$ is nonempty, Baire's theorem gives an open interval $J$ meeting $D$ on which the part in $D$ maps into one of the closed sets $C$. Any value outside $C$ occurring on $J$ has a fibre in $J$ that is closed by continuity and open by local constancy. That contradicts connectedness and $D\cap J\ne\varnothing$. Thus the image of $J$ is connected inside $C$, hence a point, also impossible. If $D$ is empty the conclusion follows by connectedness. [Thin.lean](ModularTime/Thin.lean) and [Level.lean](ModularTime/Level.lean)

**Translations agree.** Shift origins to make $f(0)=g(0)$. Choose arbitrary representatives $u(t)$ with $f(t)=g(u(t))$. For fixed $h$ form
$$
 w_h(t)=g\big(u(t+h)-u(t)\big).
$$
This expression is independent of the chosen representatives, since their differences are periods. It is continuous despite possible discontinuity of $u$. By the triangle inequality and (1),
$$
 d(w_h(t),w_h(t'))\le d(f(t+h),f(t'+h))+d(f(t),f(t')).
$$
Moreover $d(w_h(t),g(0))=d(f(h),f(0))$ for every $t$. There are arbitrarily small positive $h$ whose radius avoids the countable exclusions, by continuity and local separation of $f$. For these $h$ the path is constant by the sphere argument. Thus a shift by $h$ on the first clock acts by a single translation on the second.

Such shifts form an additive subgroup containing arbitrarily small positive elements. They are dense. Continuity of $w_h(t)$ in $h$ for each fixed $t$ gives $w_h(t)=f(h)$ everywhere. In particular
$$
 f(a)=g(s),\quad f(b)=g(t)\quad\Longrightarrow\quad f(a-b)=g(s-t).
 \tag{3}
$$
This derives the agreement of the two addition laws. [Transport.lean](ModularTime/Transport.lean)

**From translation to a single rate.** Cover $g(\mathbb R)$ by compact arcs of parameter width $d_0/3$. Their closed preimages under $f$ cover $\mathbb R$. Baire gives an interval in one preimage. Subtract its starting reading using (3). We obtain $a>0$ such that every $f(t)$ for $0\le t\le a$ has a representative with $|u|\le d_0/3$. Pick $s$ this way at $a$ and let $c=s/a$.

The set $H=\{t:f(t)=g(ct)\}$ is a closed additive subgroup containing $a$. If it has a least positive element $t$, then $t\le a$. Pick a short representative $v$ for $t/2$. Equation (3) also preserves addition, so $g(2v)=g(ct)$. Yet $|2v-ct|\le d_0$. Local separation gives $2v=ct$, whence $t/2\in H$, impossible. Therefore $H=\mathbb R$. Nonconstancy forces $c\ne0$. Restoring origins proves (2). [Agreement.lean](ModularTime/Agreement.lean) and [Ruler.lean](ModularTime/Ruler.lean)

## 3. When do two clocks share a rate?

One clock by itself has no preferred unit. Let two clocks $f,g$ have a real cross score
$$
 B(f(t),g(s))=b(t-s).
$$
It might be a transition probability or the size of a product of two projections. Suppose the descriptions using the same two sets of readings also have this invariance. The theorem reduces the new descriptions to $f(a+ct),g(a'+c't)$.

**Their units and orientations are locked if and only if the cross score is nonconstant.** Under a common shift $r$, the old lag changes by $(c-c')r$. If $c\ne c'$ this reaches every lag, forcing $b$ constant. A constant score allows arbitrary independent rates. The individual origins still need a synchronization convention or a known feature of the lag curve. On a graph of clocks, rates agree along each connected component of nonconstant comparisons. This says nothing about an absolute arrow.

The test is quantitative. If all starting pairs change score by at most $\epsilon$ under common shifts $|r|\le L$ and $|b(y)-b(x)|>\epsilon$, then
$$
 |c-c'|L<|y-x|.
$$
Otherwise $r=(y-x)/(c-c')$ contradicts the test. This requires the individual clock models to satisfy (1) exactly. The error concerns cross scores. [Synchrony.lean](ModularTime/Synchrony.lean)

### What else does a complete orbit fix?

For a differentiable unitary orbit in a fixed matrix algebra the generator acts by $A(X)=i[H,X]$. Differentiating (2) gives $[H-cK,X]=0$ for every displayed matrix $X$. Thus $H-cK$ belongs to the common commutant. A scalar commutant leaves only an irrelevant energy offset. A commuting spectator can hide arbitrary extra dynamics. Knowledge of an abstract metric alone does not give a Hilbert-space realization.

In a different direction, [Crossings](ModularTime/Crossings.lean), [Untimed](ModularTime/Untimed.lean), [AnalyticTime](ModularTime/AnalyticTime.lean) and [Generator](ModularTime/Generator.lean) prove a partial-observation theorem. Consider two nonstationary constant-speed exponential curves of bounded real-linear generators on a Banach space. They need only have **uncountably many common values**. At any transverse match the derivative of the two-parameter difference is injective, making the match isolated in the parameter plane. There are only countably many such points. At the rest the two velocities agree up to one of two signed speed ratios. One sign must occur at uncountably many first dates. Analytic continuation gives equality of those generator actions, with this ratio, on the entire curve and its real span. Uniqueness of the differential equation gives (2). These are common values in one linear space. An uncountable collection of scalar similarities alone is a different input.

The [finite-sample theorem](RECOVERY.md) and [stationary counterexamples](PRECISION.md) locate two limits. A countable dense set of common values can fail even in dimension three. A finite sample can work almost surely when an additional finite-spectrum assumption and exact arithmetic are available.

## 4. Priority and interpretation

* The most relevant older geometry theorem I found is Kivioja and Le Donne's [affineness theorem for connected nilpotent metric Lie groups](https://arxiv.org/pdf/1601.08172#page=2). It assumes the distance induces the manifold topology and considers isometries onto the second group. It covers the standard line and circle group situations. [Le Donne's homogeneous curves](https://arxiv.org/abs/1108.5830) already illustrate how much variation translation-invariant distances allow. The recurrent injective case here violates the topology assumption, and (2) permits inclusion.
* Banakh, Makarova and Mazurenko already proved uniqueness up to scale for parametrizations **of the same one-parameter topological group** and use a compact-interval Baire argument. [Their paper, section 3](https://arxiv.org/pdf/2510.10754#page=2). The missing step for the present question is (3), since the metric data do not include a group operation. The distinction between an orbit and its closure is classical. See [Gotô's work on one-parameter orbits](https://www.jstage.jst.go.jp/article/jmath1948/23/1/23_1_95/_pdf#page=1).
* In the project's separate `pending/time-gauge/questions` study at `663f3bc`, `Pace.Fits` assumes a bijection, a first-order distance rule and that small distances force close times. Its `one_time` theorem does not need exact translation invariance as an additional premise. The `clocks` application uses symmetry and a no-return condition. `Criterion.family` gives the no-return requirement as a necessary and sufficient condition under its hypotheses. The later all-or-none result addresses this stronger requirement on the inverse map. In particular an injective recurrent orbit can have a unique homogeneous parametrization here and fail their test for a continuous inverse at the same time. `Suffices.enough` combines a nonreturning universe with results on how to transport physical states and restrict the commutant. The theorem here removes the need for inverse continuity for **metric timing under (1)**. It does not imply the other physical conclusions of that study. Its `Common` result motivates the cross-score test, for which decay at infinity is unnecessary once the affine clocks are available.
* The distinction between a parametrization-invariant law and stationarity is also made explicitly by [Oreshkov and Bouvy](https://arxiv.org/abs/2608.08065). [Hrubec's 2026 methodological preprint](https://doi.org/10.5281/zenodo.22705331) separates order, orientation and chronometry as identification targets. We agree with that separation. The theorem gives a conditional uniqueness result among real homogeneous accounts. In particular it does not derive (1) from a timeless state or explain why a symmetry parameter should be called physical time.
