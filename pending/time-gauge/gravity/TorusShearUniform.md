# Timing and interference with a hidden shear momentum

Import `TorusShearUniform`. The results below are in
`ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate.Counter`.

One finite choice of the shear sensor works across a continuous range of unknown momenta of either sign. The same apparatus can test coherence and measure changes in duration. A calibration procedure also estimates elapsed time from parity counts when reference queries with the same unknown kick are available. How often the source changes sign matters. Holding a fair random sign for just two repetitions preserves information that is lost if it is redrawn before every repetition.

## What can be fixed in advance

`hidden_clock` starts with the branch parameter `c ≠ 0`, initial scale `s` and shear slot `j`. It obtains one atlas, chart window, cofinal sequence of finite mode sets, trajectory family and radius `d > 0`. Choose any lower cutoff `0 < b < d`. There are a common duration `T > 0` and speed `v > 0` on `b ≤ |p| ≤ d`. The duration and speed may depend on the band.

Fix the radiative frame, packet width, carrier offset, spacelike graph and quadrature mode. There is **one schedule** indexed by target resolution `0 < τ ≤ T`. It supplies an occupation cutoff `n ≥ 1`, simulation length parameter `k ≥ 1`, finite carrier section `L` and threshold `H > 0`. Fix any `0 < h < H`. All this precedes the unknown momentum, the query duration, the mixture weight and the required statistical confidence. The circuit has `k²` simulation rounds. Changing the confidence changes only the number of repetitions.

`fixed_experiment` makes a concrete choice of band and time range, using `d/2 ≤ |p| ≤ d`, `T/2 ≤ |t| ≤ T`, a flat graph, the fundamental mode, unit frame and width, zero offset and the six-graviton encoding of the signal vacuum. It chooses a single positive `h`. The stronger `Band.schedule` gives a common schedule for all normalized radiative inputs in a prescribed compact set and any permitted reserve.

These results use the clipped reduced homogeneous Einstein dynamics and the existing graph echo. They require coherent access to forward and inverse evolution for the same query duration. The thresholds are existence results. They give neither a numerical hardware budget nor a guarantee at a prescribed physical value of `h`. The underlying quantum system remains infinite dimensional. The controls, truncations and repeated measurements are finite in this model.

## Clock reading

Write `z(p,t)` for the normalized shear pointer on the corresponding exact trajectory and set

```
F(p,t) = sin(sin z(p,t) − sin z(−p,t))
r(p)   = |∂t F(p,0)| / 2
v      = min r(p) on b ≤ |p| ≤ d
η      = v τ
δ      = η / 64
```

`Fan.band` proves that the minimum is attained and positive, and shortens the common time window to get, for every `|t|, |u| ≤ T`,

```
r(p) |t−u| ≤ |F(p,t)−F(p,u)| ≤ 3 r(p) |t−u|.
```

For the same hidden launch let `x` be the input and `y` its actual oscillator parity reflection, carrying kick `−p`. Let `A` be the probability of a positive parity score after interrogating `(x+i y)/√2` and `Q(z)` the score for a classical mixture of `x` and `y` with weight `z`. `Calibrated.fringe` gives

```
|A − (1/2 − F(p,t)/4)| < δ
|Q(z) − 1/2| < δ    for every 0 ≤ z ≤ 1.
```

`Calibrated.ticks` gives a lower bound `v |t−u|/4 − 2δ` on the change in the actual coherent probability. The two probabilities must be compared at the same kick. The speed can differ across launches.

### An empirical calibration

`Band.timer` supplies the schedule uniformly over each compact set of inputs. `Calibrated.time_samples` times any query `|t| ≤ T` to absolute error below `τ` with failure probability at most `e`. It needs a repeatable source with the same hidden magnitude and sign, a stable coherent preparation, and reference queries of known duration across the common window.

Use the grid from `−T` to `T` with spacing `τ/12` and the last point clipped at `T`. Add one tag for the unknown query. On every independent repetition choose a tag uniformly and record its parity bit. Return the reference duration whose positive count is closest to the positive count of the unknown query. The tag priors agree, so there is no division by a random count. `estimate` uses only the tagged record, `T` and `τ`.

For `m = ⌈24T/τ⌉ + 2` tags, one sufficient sample count is

```
timeShots = ⌈log(4m/e) / (2 (η/(64m))²)⌉ + 1.
```

The proof controls all tag frequencies at once, then uses the same `r(p)` for the best nearby grid point and the measured minimizer. It assumes no knowledge of that individual speed. There is no claim that the count is optimal or that an absolute time can be inferred from one uncalibrated score.

## Discriminating coherence

With `τ ≤ |t| ≤ T`, the pre-query score agrees exactly with every mixture. After the query it differs from each by more than `r(p)|t|/8`. The single-arm port probabilities differ by more than `r(p)|t|/4`. `Calibrated.recoil` includes these results, a change in the coherent score and a lower bound on the detector commutator acting on the launch.

For `0 < e ≤ 1/4`, set `shots(w,e) = ⌈128 log(4/e) / w²⌉ + 1`. Report coherence when the observed fraction of positive bits differs from one half by more than `w/8`. Both error probabilities are at most `e` with this many independent records, even when the recorded bit probability has a fixed additive bias of magnitude at most `w/32`.

| Behavior of the hidden sign | Record and threshold parameter | Necessary bound for some allowed launch |
| --- | --- | --- |
| Held fixed for all repetitions | One parity bit, `w = η` | `log(1/e) ≤ 16 N η²` |
| Fair sign held for two repetitions, independently redrawn between pairs | One agreement bit per pair, `w = η²/8` | `log(1/e) ≤ 128 N η⁴` |
| Independent fair sign before every repetition | The one-copy law equals the balanced mixture for every finite measurement | The full independent records agree exactly |

Here `N` counts records, so the second row uses `2N` interrogations. The lower bounds allow arbitrary randomized processing of the ordered parity bits. The paired lower bound retains both raw bits per pair. They hold at a kick attaining `v`, at time `τ`, even with ideal recording. See `Calibrated.samples`, `Calibrated.necessary`, `Calibrated.pair_samples`, `Calibrated.pair_necessary` and `randomized_records`.

For the pair effect, let `B` be the coherent probability after reversing the sign. The identity `(A+B)/2 = Q(1/2)` holds exactly even when the arms overlap. A fair sign shared by a pair increases the agreement probability above independent balanced dephasing by `2(A−Q(1/2))²`. The classifier also works against independent classical arm mixtures with different fixed weights in the two positions. A classical source with extra shared noise can generate correlations. This test targets the specified alternatives and does not rule out every correlated classical model.

## Why a positive lower cutoff matters

For any normalized radiation, `pre_gram` factors the exact launch Gram kernel into the radiation inner product and the vacuum pulse kernel. Widening the radiation input class cannot increase the separation of the two arms in this encoding.

Take any finite-outcome measurement on each fresh copy, repeated independently, followed by any randomized decoder. Even choosing a different measurement for each hidden kick cannot evade `kick_cost`. To have both errors at most `0 ≤ e < 1/2` against the balanced mixture one needs

```
h (1−2e)² ≤ 2 N p² C(a,ρ,h)²
C(a,ρ,h) = ‖basisWave 1‖ / (√2 ρ) + h price(a,ρ).
```

The bound uses the actual clipped packet estimate and the affinity of the two finite outcome laws. It allows outcomes with zero probability. With fixed chart and width, fixed positive `h` and finite `N`, `no_punctured_band` rules out uniform success all the way to arbitrarily small nonzero kicks. This converse concerns repeated single-copy measurements. Collective or adaptive protocols are outside its scope.

## Proof and verification

`Fan.compact` first obtains a uniform strong approximation over the whole closed kick and time rectangle, including zero kick, and compact sets of radiation. A hypothetical bad sequence has a convergent subsequence. The moving-launch estimate, boundedness and continuity of the exact family rule out that subsequence. `Uniform.Tracks` and `Uniform.Stages` propagate the estimates through the coupled kicks. `Fan.records` reaches the actual phase and port observables. `Band.overlap` separates the opposite launches on a band away from zero. `Band.phases` retains uniformity through the finite splitter simulation and controls the full phase family.

The 20 modules use Lean 4.24 with `-j2 --trust=0 -DwarningAsError=true`. The series prints 91 distinct axiom reports covering all public theorems, definitions, abbreviations and structures. The aggregate imports the protocol, timing, pair tests and obstruction.
