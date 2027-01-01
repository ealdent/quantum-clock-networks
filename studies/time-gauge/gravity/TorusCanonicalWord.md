# Coherent pulse words on the nonlinear neutral clock

Import `TorusCanonicalWord`. All declarations below live in
`ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent`.

## What is fixed

`physical_words s hc ρ` chooses a positive window on the actual atlas with
\(c\ne0\), a common six-graviton apparatus \(P\), a particle cap \(N(h)\)
and a word budget \(M(h)\). Both integer schedules tend to infinity as
\(h\downarrow0\). They precede the choice of tested graphs, epochs, lags,
input compact set and tolerance. The extra carrier energy offset satisfies
\(6h\,\mathrm{level}(h)\to0\). This controls only that offset.

The returned `Deployed` certificate has two uses.

* `Deployed.resolve` covers any family of distinct candidates indexed by
  an arbitrary type, using `Surface.resolves_pair`. The threshold for
  small \(h\) can depend on the selected pair. `arbitrary_family` is
  the corresponding standalone extension of `Surface.countable_family`.
* `Deployed.horizon` supplies a single smearing menu and an epoch
  threshold for each positive Hubble parameter and spacelike reference
  graph. `HorizonTest` gives the uniform coherent result below. The
  tested expansion \(c_0\), epoch \(t\) and lag \(r\) are program
  parameters. The actual internal chart reading \(\tau\) ranges over the
  whole window of the nonlinear carrier with its own parameter \(c\).

## Operators and comparison

One `Built` pair of rational signed-mode tables implements both paths of a
trial. A command \(a(u)\) uses the detector with strength \(u/16\), and
\(b(u)\) uses the reference with strength \(u/\mathrm{probeFactor}(i)\).
`path` multiplies the actual table unitaries in word order. Its membership
in the neutral instrument algebra holds exactly. With two paths \(L,V\)
the unitary two-port circuit has output operators
\[
             (L+e^{i\alpha}V)/2,\qquad (L-e^{i\alpha}V)/2 .
\]
`circuit_eq`, `born`, `povm` and `effect_mem` prove the amplitudes,
probabilities, normalization and physical algebra membership at finite
cuts. The coherent sum retains the relative phase.

`joint` works for any calibrated trial and any fixed bounds on word
length and absolute command strength, uniformly in both words and all
phases. The input is a unit finite neutral state within \(h\) of
\(P.\mathrm{initial}(h,x)\), followed by the actual matched nonlinear
transport to \(\tau\). The free comparison uses
\(\mathrm{flow}(\mathrm{elapsed}(s,c,\tau))x\) as its input. `Agrees`
bounds the whole qubit–field output error in Hilbert norm and the
absolute error of each probability. The estimates are uniform for unit
\(x\) in any fixed compact subset of the full radiative Hilbert space,
including states with unbounded particle or momentum support.

## Growing budgets and later epochs

The proof has two diagonal choices. First, `Box m` bounds the nonzero
mode coefficients by \(m/\omega^4\), with zero coefficient at momentum
zero. These compact product boxes exhaust all smooth spacelike sources
by the graph weighted-mode estimate. The truncated field varies in
operator norm on each box. `sectors` uses the exponential series with a
common mass majorant to remove the truncation uniformly on each fixed
number sector. Finite covers and isometry give `cutoff_box` on arbitrary
compact inputs. Combined with the bounded-generator comparison this
gives `uniform_sources`, one cap schedule for every fixed box.

Second, `box_image` and `box_reach` enclose all intermediate free states
at fixed length within compact sets. Telescoping and a second diagonal
selection on a dense sequence give `Uniform.capacity`. This fixes
\(M(h)\) before the compact set is specified. On a horizontal graph the
normal slope vanishes. The inverse flux conversion is the identity, and
the weighted energy bound of a fixed datum is independent of the
horizontal height. Hence `hypothesis_box` puts the menu at **every**
epoch in one fixed box. `Capacity.issued` works for all such epochs at
once, all unit-bounded commands of length at most \(M(h)\) per path,
all phases, matched frames, internal readings and permitted roundings.
The finite launch list `shelf` is chosen without the hypotheses.
`catalog_epochs` gives a finite bank of rational tables at each small
\(h\), sufficient for all these epochs with a shared reference. The
strengths, phase and apparatus calibration remain real controls.

Write \(S=e^{H t}\), \(g=(1-e^{-H r})/H\), \(H>0\), \(r>0\), and let
\(\kappa\) be the horizon sensitivity. `Capacity.horizon` transfers all
three alternatives of `coherent_upper` for every \(t\) past its threshold.
Each row requires its listed length to be at most \(M(h)\).

| Per-path length | Sufficient inequality | Ideal action |
| --- | --- | --- |
| \(2m\) | \(\pi S\le2\kappa m^2g\) | Matching endpoints |
| \(\le4m\) | \(\pi S\le4\kappa m^2g\) | Both paths return |
| \(\le8m+4\) | \(\pi S\le16\kappa m g\) | Both return, excursions confined to one |

For the two candidates the plus-port probabilities are within the
chosen tolerance of one and zero. In either restoring case the **joint**
output is within tolerance of the indicated port tensored with the
actual incoming state at the reading, up to a scalar phase independent
of that input. `late` gives the fixed-program statement. For any
prescribed sequence of late pairs, `Capacity.sequence` selects confined
restoring words before choosing \(h\), input compact or tolerance. An
initial segment of the sequence, of length tending to infinity, works
at once. Epochs may diverge and positive lags may shrink along the
sequence. No relation between \(h\) and the reachable index or unbounded
word length is claimed.

## What the contrast measures

The two candidate programs can use the same reference table, both
words, phase, launch and reading. Their detector coefficients encode
the respective graph hypotheses. At an error at most one half, in the
presence of a unit launch, `Tested.different` proves these detector
tables must differ when the reference is shared. More precisely,
`Tested.price` proves
\[
  1-2\varepsilon <
  \frac{\sqrt{\#\mathrm{modes}\,(4N+2)}}{16}
  \,\|A_1-A_2\|_\infty\,
  (\mathrm{travelA}(L)+\mathrm{travelA}(V)).
\]
This follows by perturbing each detector kick and summing the resulting
path errors on the same unit input. The result compares distinct graph
programs on a common nonlinear apparatus. It gives no procedure for an
autonomous device with one unchanged detector to learn an unknown
epoch. It also provides no total energy, computational complexity, or
operator-norm convergence guarantee.
