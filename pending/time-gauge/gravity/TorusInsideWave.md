# An interior three-wave test

In `ADM.Quantum.TorusAtlas.Clip.InsideWave`, `three_wave ha` works for every atlas `u` and every `ha : Window u a`. It chooses one triangle before choosing the amplitude, widths or cutoff. Every sufficiently small positive \(d\) works. Given a tolerance \(\varepsilon>0\), `exists_test ha hε` returns \(i,j,k,d\) with \(0<d<\min(\varepsilon,a/4)\).

## What changes at the eight corners

The incoming rays are \((3,0,0)\) and \((0,4,0)\) in one of the two orders. The output ray is their sum \((3,4,0)\). Each site selects one polarization. `Triad.closed` records the vector identity and `Triad.distinct` gives pairwise distinct sites. The proof of `triangle` retains the ray information when extracting a nonzero polarization entry from `Boundary.distinct_cross`.

Write \(\delta_\ell\) for the unit cosine slot in normalized chart coordinates, implemented by `Boundary.delta`. For \(x,y,z\in\{-1,+1\}\), `point i j k d x y z` gives
\[
  q=zd\,\delta_k,\qquad p=xd\,\delta_i+yd\,\delta_j .
\]
`position`, `momentum` and `shear_zero` specify all coordinates, including the zeros. The harmonic index is \(1\) for cosine and \(0\) for sine. On the entire filled box \([-1,1]^3\), the two norms are at most \(d\). `Test.solid` gives strict interior bounds, chart membership and the exact vacuum equations there. In the charge series every term vanishes because both sine coordinates are zero.

`Corner` is a triple of booleans with `true` selecting \(+1\). `corner` and `cornerLabel` are injective on those eight inputs. This statement concerns coordinates and canonical labels. It does not imply eight distinct translation orbits or eight orthogonal physical states.

## Signed contrast and coefficient

For \(F_d(x,y,z)=u.H(s,q,p)\), `contrast` identifies the finite sum
\[
  \Delta(d)=\sum_{x,y,z=\pm1}xyz\,F_d(x,y,z)
\]
with `Boundary.cube (energy u i j k d)`. A common additive reference cancels by `alternating_shift`. The selected leading coefficient is
\[
  L=8 D^3 u.hw(s,0,0)
       [\operatorname{weaken}(pm_i),\operatorname{weaken}(pm_j),
         \operatorname{weaken}(qm_k)]\ne0 .
\]
The normalized directions already contain the envelope factors. `cube_value` gives \(\Delta(d)=8d^3\,\mathrm{response}(w)\) for some weakened chart point within \(|d|\) of \((s,0,0)\). Continuity of the third derivative proves the two-sided punctured limit \(\Delta(d)/d^3\to L\) in `cube_limit`. Hence \(L\Delta(d)>0\) for every sufficiently small positive \(d\). The bound \(d<a/4\) by itself only guarantees interiority.

## Inputs for a timing theorem

`import TorusInsideWave` and open the namespace above. The shortest route for a fixed tolerance is

```lean
obtain ⟨i,j,k,d,hd,t⟩ := exists_test ha hε
have nonzero := t.nonzero
have v := t.at_corner b ρ w
have launchCenter := v.section_center (Finset.Subset.refl _)
```

Here `w : Corner` and the section consists of exactly the three selected sites. For real signs satisfying `hx : x^2 = 1` and likewise for \(y,z\), use `t.vertex b ρ hx hy hz` and `v.center J hJ`. The frame `b` and width `ρ` carry their own positivity conditions. The canonical label of `point` is `label b ρ i j k d x y z`.

* `v.ball`, `v.vacuum` and `v.recover` give the physical state and its exact recovery from the canonical label at unit scaling.
* `v.ne`, `v.balanced`, `v.summable` and `v.finite` supply the packet hypotheses. `v.support` and `v.card` identify exactly six circular slots. At each site the two complex labels are negatives of each other by `v.opposite`. Every shear component vanishes by `v.shear`.
* For `hS : sites i j k ⊆ S`, `v.cutoff hS` fixes the state and `v.extend hS` recovers the full label by extension by zero. `v.section_center hS` and `v.continuum` cover the two fixed choices.
* For `J : ℝ → Short.Section`, the only requirement is `hJ : ∀ᶠ h in 𝓝[>] (0:ℝ), Covers i j k (J h)`. Apply `t.center b ρ J hJ w` for this case. A continuum choice always qualifies. Each finite choice must eventually include the three sites. `v.joint` gives one neighborhood for all qualifying sections, and `t.signed_samples b ρ hK` gives the strict sign at any such section.

The endpoint of the proof is `Short.Center` at launch. Packet preparation and propagation are separate steps.
