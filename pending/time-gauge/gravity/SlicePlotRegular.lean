import SlicePlotBase
import SliceMixed

/-! # Germ calculus for smooth plots of surfaces -/
noncomputable section
namespace ADM.Slice
open Filter
open scoped ContDiff Topology
set_option maxHeartbeats 700000

variable {f : Frame} {S : Finset X} {x : X} {E U : Surface}
variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {p : P} {q : Q} {Y Z : P → Surface}

theorem Good.mem (h : Good f S E) (hx : x ∈ S) : jet E x ∈ f.dom :=
  (h x hx).self_of_nhds.2

theorem Regular.smoothAt {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : X → B} (h : Regular S B F) (hx : x ∈ S) : ContDiffAt ℝ ∞ F x :=
  (h x hx).self_of_nhds

theorem Plot.joint (h : Plot S Y p) (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (Function.uncurry Y) (p,x) :=
  (h x hx).self_of_nhds

theorem Plot.along (h : Plot S Y p) (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (Function.uncurry Y) (p,y) := by
  have ht : Tendsto (fun y => (p,y)) (𝓝 x) (𝓝 (p,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ht.eventually (h x hx)

theorem Plot.apply (h : Plot S Y p) (hx : x ∈ S) :
    ContDiffAt ℝ ∞ (fun r => Y r x) p :=
  (h.joint hx).comp p (contDiffAt_id.prodMk contDiffAt_const)

theorem Plot.regular (h : Plot S Y p) : Regular S V (Y p) := by
  intro y hy
  filter_upwards [h.along hy] with z hz
  exact hz.comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- Finiteness of the label set gives a joint neighborhood for all labels. -/
theorem Plot.eventually_plot (h : Plot S Y p) :
    ∀ᶠ r in 𝓝 p, Plot S Y r := by
  refine (eventually_all_finset S).mpr fun y hy => ?_
  have ht : Tendsto (fun r => (r,y)) (𝓝 p) (𝓝 (p,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact ht.eventually (eventually_eventually_nhds.mpr (h y hy))

theorem Plot.admissible (h : Plot S Y p) (hg : Good f S (Y p)) (hx : x ∈ S) :
    ∀ᶠ r in 𝓝 (p,x), jet (Y r.1) r.2 ∈ f.dom := by
  have hj : ContDiffAt ℝ ∞ (fun r : P × X => jet (Y r.1) r.2) (p,x) :=
    (h.joint hx).prodMk (smooth_fderiv (h.joint hx))
  exact hj.continuousAt.eventually (f.isOpen.eventually_mem (hg.mem hx))

theorem Plot.eventually_good (h : Plot S Y p) (hg : Good f S (Y p)) :
    ∀ᶠ r in 𝓝 p, Good f S (Y r) := by
  refine (eventually_all_finset S).mpr fun y hy => ?_
  have ht : Tendsto (fun r => (r,y)) (𝓝 p) (𝓝 (p,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.eventually_plot, ht.eventually
    (eventually_eventually_nhds.mpr (h.admissible hg hy))] with r hr hdom
  have ht' : Tendsto (fun z => (r,z)) (𝓝 y) (𝓝 (r,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (hr.regular y hy).and (ht'.eventually hdom)

theorem Plot.comp {g : Q → P} (h : Plot S Y (g q))
    (hg : ∀ᶠ r in 𝓝 q, ContDiffAt ℝ ∞ g r) :
    Plot S (Y ∘ g) q := by
  intro y hy
  have ht : Tendsto (fun r : Q × X => (g r.1, r.2)) (𝓝 (q,y)) (𝓝 (g q,y)) :=
    ((hg.self_of_nhds.continuousAt.comp continuousAt_fst).prodMk_nhds continuousAt_snd)
  have hfst : Tendsto Prod.fst (𝓝 (q,y)) (𝓝 q) := continuousAt_fst
  filter_upwards [ht.eventually (h y hy), hfst.eventually hg] with r hr hgr
  exact hr.comp r ((hgr.comp r contDiffAt_fst).prodMk contDiffAt_snd)

theorem Plot.const (p : P) (hu : Regular S V U) : Plot S (fun _ => U) p := by
  intro y hy
  have ht : Tendsto Prod.snd (𝓝 (p,y)) (𝓝 y) := continuousAt_snd
  filter_upwards [ht.eventually (hu y hy)] with r hr
  exact hr.comp r contDiffAt_snd

theorem Plot.add (h : Plot S Y p) (hz : Plot S Z p) : Plot S (fun r => Y r + Z r) p := by
  intro y hy
  filter_upwards [h y hy, hz y hy] with r hr hzr
  exact hr.add hzr

theorem Plot.smul (h : Plot S Y p) {a : P → ℝ}
    (ha : ∀ᶠ r in 𝓝 p, ContDiffAt ℝ ∞ a r) : Plot S (fun r => a r • Y r) p := by
  intro y hy
  have ht : Tendsto Prod.fst (𝓝 (p,y)) (𝓝 p) := continuousAt_fst
  filter_upwards [h y hy, ht.eventually ha] with r hr har
  exact (har.comp r contDiffAt_fst).smul hr

theorem Plot.line (he : Regular S V E) (hu : Regular S V U) (r : ℝ) :
    Plot S (ADM.Slice.line E U) r :=
  (Plot.const r he).add ((Plot.const r hu).smul (a := id) (Eventually.of_forall fun _ => contDiffAt_id))

theorem Plot.linePlot (h : Plot S Y p) (hz : Plot S Z p) (r : ℝ) :
    Plot S (fun q : P × ℝ => ADM.Slice.line (Y q.1) (Z q.1) q.2) (p,r) := by
  have hfst : ∀ᶠ q in 𝓝 (p,r), ContDiffAt ℝ ∞ Prod.fst q := Eventually.of_forall fun _ => contDiffAt_fst
  exact (h.comp (g := Prod.fst) hfst).add
    ((hz.comp (g := Prod.fst) hfst).smul (a := Prod.snd) (Eventually.of_forall fun _ => contDiffAt_snd))

#print axioms Plot.eventually_good
#print axioms Plot.comp
#print axioms Plot.line
#print axioms Plot.linePlot

end ADM.Slice
