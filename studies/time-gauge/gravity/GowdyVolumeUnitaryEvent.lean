import GowdyVolumeUnitaryExtension

/-! # The signed crossing observable is ordinary multiplication on the chart -/
noncomputable section
namespace ADM.Gowdy.VolumeUnitary
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F) {x z : Kin E} {R : ℝ}

section
open ArealWindow
omit [CompleteSpace E] in
theorem event_fixed {S : Set ℝ} (hS : MeasurableSet S) {v : Kin E}
    (h : ‖event hS v‖^2 = ‖v‖^2) : event hS v = v := by
  have he : ⟪event hS v,event hS v⟫_ℂ = ⟪v,event hS v⟫_ℂ := by
    rw [event_inner,event_idem]
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ),← he,inner_self_eq_norm_sq,h]
  ring

theorem intertwine (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (x : Kin E) :
    event hS (chart G c x) = chart G c ((crossing A c).event hS x) := by
  let y := (crossing A c).event hS x
  have he : (crossing A c).event hS y = y := (crossing A c).event_idem hS x
  have hp : event hS (chart G c y) = chart G c y := by
    apply event_fixed hS
    rw [chart_event,he,LinearIsometry.norm_map]
  have hn := chart_event G c hS (x-y)
  rw [map_sub,map_sub,map_sub,he,hp,show (crossing A c).event hS x = y from rfl,sub_self,
    norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

theorem chart_inner (c : ℝ) (x y : Kin E) :
    ⟪chart G c x,chart G c y⟫_ℂ = ⟪x,y⟫_ℂ := (chart G c).inner_map_map _ _

theorem local_inner (c : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (x y : Kin E) :
    (∫ b in S, ⟪chart G c x b,chart G c y b⟫_ℂ) =
      ⟪x,(crossing A c).event hS y⟫_ℂ := by
  rw [← event_coefficient hS,intertwine,chart_inner]

end

#print axioms event_fixed
#print axioms intertwine
#print axioms chart_inner
#print axioms local_inner

end ADM.Gowdy.VolumeUnitary
