import GowdyVolumeLimitMeasure

/-! # Existence of both normalized limiting probability laws -/
noncomputable section
namespace ADM.Gowdy.VolumeLimit
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeSharp VolumePack VolumeFlow
open ArealFourier (fourier)
open scoped ENNReal
variable {D a b c d h ε : ℝ} {f g : Plane → ℝ} {F : ℕ → Plane → ℝ}

theorem of_tails (Q : ℝ → ℝ) (hm : Monotone Q) (hc : Continuous Q)
    (hp : ∀ r, Q r ∈ Icc 0 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, Q (-L) < ε ∧ 1-Q L < ε) : Distribution Q := by
  refine ⟨hm,hc,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro ε hε
    obtain ⟨L,h,_⟩ := ht ε hε
    filter_upwards [eventually_le_atBot (-L)] with r hr
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hp r).1]
    exact (hm hr).trans_lt h
  · intro ε hε
    obtain ⟨L,_,h⟩ := ht ε hε
    filter_upwards [eventually_ge_atTop L] with r hr
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hp r).2)]
    exact (sub_le_sub le_rfl (hm hr)).trans_lt h

theorem volume_dist (hf : Profile D f) (hD : 0 ≤ D) (t : ℝ) :
    Distribution (fun c => f (t,c)) := by
  refine of_tails _ (fun _ _ h => hf.cone le_rfl (by simpa using h))
    ((continuous hf).comp (continuous_const.prodMk continuous_id))
    (fun c => hf.prob (t,c)) ?_
  intro ε hε
  obtain ⟨L,_,h⟩ := volume_window hD (abs_nonneg t) hε
  exact ⟨L,(h f hf (t,-L) le_rfl).1 le_rfl,(h f hf (t,L) le_rfl).2 le_rfl⟩

theorem area_dist (hf : Profile D f) (c : ℝ) :
    Distribution (fun t => 1 - f (t,c)) := by
  refine of_tails _ (fun x y h => sub_le_sub le_rfl (hf.cone h (by linarith)))
    (continuous_const.sub ((continuous hf).comp (continuous_id.prodMk continuous_const)))
    (fun t => ⟨sub_nonneg.mpr (hf.prob (t,c)).2,sub_le_self _ (hf.prob (t,c)).1⟩) ?_
  intro ε hε
  obtain ⟨L,_,h⟩ := area_window (D := D) (abs_nonneg c) hε
  exact ⟨L,(h f hf (-L,c) le_rfl).1 le_rfl,
    by simpa only [sub_sub_cancel] using (h f hf (L,c) le_rfl).2 le_rfl⟩

#print axioms of_tails
#print axioms volume_dist
#print axioms area_dist

end ADM.Gowdy.VolumeLimit
