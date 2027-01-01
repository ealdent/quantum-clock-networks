import SliceConeCharacteristic
import SliceConeRecoverSix
import SliceConePeel
import SliceConeTiltBase

/-! # Overlapping positive weights force equal oriented metric data -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair Ensemble
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : ι → Op E} {F : ι → Frame} {i j i₀ : ι} {z : Jet} {h : ℝ}
  {l : Cov}

theorem one_direction (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hz : z ∈ Multi.common F) (he : ∀ k, Pulse F i₀ P h k) (hn : P i * P j ≠ 0)
    (hl : l ≠ 0) :
    timeForm (F i₀) z ((F i).n z) = timeForm (F i₀) z ((F j).n z) ∧
    l (pull (F i₀) z ((F i).n z)) = l (pull (F i₀) z ((F j).n z)) ∧
    l ((F i).up z l) = l ((F j).up z l) := by
  have hr (k : ι) := timeForm_ne (hz i₀) (hz k)
  have hm (k : ι) := mass_pos (hz k) hl
  have hd := characteristic hh hz he l
  obtain ⟨h₀,h₁,h₂⟩ := identify ha hp ht hr
    (fun k => speeds (hr k) (hm k)) hd hn
  refine ⟨h₀,?_⟩
  rw [← h₀] at h₁ h₂
  exact recover_speeds (hr i) (hm i) (hm j) h₁ h₂

/-- The six directions eᵢ+eⱼ for i≤j suffice. Each is tested along a
neighborhood of tilts. No derivative assumption on the effects is used. -/
theorem overlap (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hz : z ∈ Multi.common F) (he : ∀ k, Pulse F i₀ P h k) (hn : P i * P j ≠ 0) :
    (F i).n z = (F j).n z ∧ (F i).g z.1 = (F j).g z.1 := by
  have hd (k m : Fin 3) := one_direction ha hp ht hh hz he hn (ray_ne k m)
  have he₀ := (hd 0 0).1
  have hx : pull (F i₀) z ((F i).n z) = pull (F i₀) z ((F j).n z) := by
    funext k
    have e := (hd k k).2.1
    simp only [ray,axisCov,ContinuousLinearMap.add_apply,ContinuousLinearMap.proj_apply] at e
    linarith
  have hn' : (F i).n z = (F j).n z := by
    calc
      _ = _ := (split (hz i₀) ((F i).n z)).symm
      _ = _ := by rw [he₀,hx]; exact split (hz i₀) ((F j).n z)
  exact ⟨hn',recover_six (hz i) (hz j) hn' (fun k m _ => (hd k m).2.2)⟩
#print axioms one_direction
#print axioms overlap

end Cone

end ADM.Slice
