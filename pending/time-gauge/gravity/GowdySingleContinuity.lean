import GowdySingleSharp

/-! # Maximal classes of reports that a single finite readout can estimate

Continuity on the prior and coincidence at equal-area pairs are
necessary even for nonlinear continuous finite-output detector laws.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set
open scoped Classical

variable {Y : Type*} [MetricSpace Y] {K : Set Point} {f : Point → Y}

/-- The laws in Detector are continuous and normalized on the unit sphere.
Allow a new arbitrary classical output table for each desired accuracy. -/
def Learns (K : Set Point) (f : Point → Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ R : Detector, ∃ table : R.Outcome → Y, ∀ z ∈ K,
      (∑ i ∈ Finset.univ.filter (fun i => δ ≤ dist (f z) (table i)), R.law i z) < ε

def Identifiable (K : Set Point) (f : Point → Y) : Prop :=
  ContinuousOn f K ∧ ∀ z ∈ K, ∀ w ∈ K, Blind z w → f z = f w

/-- If two inputs give the same law, at least one must often fail at
any resolution below half their target distance. The same comparison
works when only the probability of one fixed event is close. -/
theorem Detector.proximity (R : Detector) (table : R.Outcome → Y) {δ : ℝ}
    (h : ∀ z ∈ K,
      (∑ i ∈ Finset.univ.filter (fun i => δ ≤ dist (f z) (table i)), R.law i z) < 1/3)
    {z : Point} (hz : z ∈ K) :
    ∃ g : Point → ℝ, Continuous g ∧ g z < 1/3 ∧
      (∀ w, (∀ i, R.law i z = R.law i w) → g z = g w) ∧
      ∀ w ∈ K, g w < 2/3 → dist (f w) (f z) < 2*δ := by
  let F := fun y => Finset.univ.filter (fun i => δ ≤ dist (f y) (table i))
  let g := fun w => ∑ i ∈ F z, R.law i w
  refine ⟨g,continuous_finset_sum _ (fun i _ => R.law_cont i),h z hz,fun w he =>
     Finset.sum_congr rfl (fun i _ => he i),?_⟩
  intro w hw he
  by_contra! hdist
  have hb : 1 ≤ (∑ i ∈ F w, R.law i w) + g w := by
    rw [←R.law_total w]
    dsimp only [g,F]
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hn := R.nn i (Physical.evolve w.1 w.2 R.input)
    change 0 ≤ R.law i w at hn
    have ht := dist_triangle_right (f w) (f z) (table i)
    split_ifs <;> linarith
  have hf : (∑ i ∈ F w, R.law i w) < 1/3 := h w hw
  linarith only [hf,he,hb]

theorem Learns.continuous (h : Learns K f) : ContinuousOn f K := by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro δ hd
  obtain ⟨R,table,he⟩ := h (δ/2) (by positivity) (1/3) (by norm_num)
  obtain ⟨g,hg,hz',_,hw⟩ := R.proximity table he hz
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt (x:=z) (gt_mem_nhds (show g z < 2/3 by linarith only [hz'])))
  refine ⟨ε,hε,fun {w} h h' => ?_⟩
  exact (hw w h (hb (Metric.mem_ball.mpr h'))).trans_eq (by ring)

theorem Learns.identifiable (h : Learns K f) : Identifiable K f := by
  refine ⟨h.continuous,?_⟩
  intro z hz w hw hq
  rcases hq with rfl|⟨h₁,h₂⟩
  · rfl
  by_contra hne
  have hp := dist_pos.mpr hne
  let δ := dist (f z) (f w) / 2
  obtain ⟨R,table,he⟩ := h δ (by unfold δ; positivity) (1/3) (by norm_num)
  have eq (i : R.Outcome) : R.law i z = R.law i w := by
    simp only [Detector.law,h₁,h₂,Physical.evolve_self]
  obtain ⟨g,_,hz',hh,hg⟩ := R.proximity table he hz
  have he' := hh w eq
  have hq := hg w hw (by linarith only [hz',he'])
  rw [dist_comm] at hq
  unfold δ at hq
  linarith only [hq]

#print axioms Learns.continuous
#print axioms Learns.identifiable

end ADM.Gowdy.Single
