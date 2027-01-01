# Cubic contact and singular spatial densities

The three modules use `ADM.Slice`. The spatial space can be any finite
measure space. All integrals of algebra elements are Bochner integrals
in a complete real normed algebra, including bounded complex operators
with the real scalar action.

## A single time

`SliceContactBound` defines `ContactSets μ ν F G m`. For almost every
first point x there is a measurable set of second points of measure at
most m, outside which F(x) and G(y) commute almost everywhere. No
measurable choice in x is needed. Pulling the two bounded commutator maps
through the integrals separately and applying Cauchy–Schwarz on each
exceptional set gives `ContactSets.bound`,
\[
 \left\|\left[\int F\,d\mu,\int G\,d\nu\right]\right\|
 \le 2\|F\|_{L^1(\mu)}\sqrt m\,\|G\|_{L^2(\nu)}.
\]
This needs neither joint measurability of the exceptional sets nor a
Fubini exchange.

In `SliceContact`, `ContactAt μ R Y t C` has three fields.

* `mean` gives integrability and \(Y(s)=\int R(s,x)\,d\mu\) near t,
  including at t.
* `square` gives integrability of the squared norm at nearby distinct
  times. At t itself only the first moment is needed.
* `cone` gives `ContactSets` between the t and s slices with budget
  \(C|s-t|^3\) for nearby distinct times.

Put \(M(s)=\int\|R(s,x)\|^2\,d\mu\). If the mean is differentiable at t,
`ContactAt.quantitative` gives, for every \(b<\|[Y(t),Y'(t)]\|^2\),
\[
 b < 4\|R(t,\cdot)\|_1^2 |C|\, |s-t| M(s)
\]
throughout a sufficiently small punctured neighborhood. `blowup` gives
a positive lower bound on \(|s-t| M(s)\) there whenever the commutator
is nonzero. `bounded`, `commutes` and `frequent` give commutation under
bounded M, vanishing scaled cost, or arbitrarily small scaled cost along
a subsequence. `interval` shows that finite time integral of M on any
nondegenerate interval touching t already suffices.

## A path requires no uniform estimate

`ContactAt.countable` applies to one family R over time. Each bad time
must be isolated on the right in some integer sublevel set of M, since
M diverges at all sufficiently close distinct times. Such points are
countable in the real line. This argument does not require measurability
in time. The numerical integral M at a possible exceptional base point
may be assigned any finite value. Lean uses zero for a nonintegrable
function, and the lower estimate is used only at integrable neighbors.

`ContactAt.on_Icc` therefore gives commutation everywhere, endpoints
included, for a continuously differentiable mean satisfying `ContactAt`
at almost every interior time. Neither a uniform spatial bound nor a
finite time integral is required.

`SliceContactDrift` applies this to the Heisenberg evolution of a bounded,
time-independent, self-adjoint detector. `ContactAt.view_fixed_of_slices`
takes the mean identities and square integrability separately on each
interior slice, with a cone coefficient allowed to depend on the first
slice. `view_fixed` takes the more local almost-everywhere hypothesis.
For every positive h, both imply `view A h Y t = Y` by `drift_zero`.
The argument applies to a proposed local description of that detector
only after the mean identities and the cubic contact property have been
established. It does not treat distribution-valued densities or an
unbounded detector.
