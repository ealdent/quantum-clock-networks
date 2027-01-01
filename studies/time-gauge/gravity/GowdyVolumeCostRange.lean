import GowdyVolumeCostGap
import GowdyVolumeUnitary

/-! # Saturating the spectral bound changes the allowed volume data -/
noncomputable section
namespace ADM.Gowdy.VolumeCost
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeCurrent
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Model E} {x z w : Kin E} {R a b l r t : ℝ} (d e : Cut A)

open VolumeChart VolumeUnitary
variable [Nontrivial E] [FiniteDimensional ℂ E]

theorem kernel_iff (b : ℝ) :
    (∀ x, d.model.C b x = 0 → x = 0) ↔ d.amount b < ground A b := by
  constructor
  · intro h
    refine lt_of_le_of_ne (maximal A d b) ?_
    intro he
    obtain ⟨v,hv,hc⟩ := zero_mode A b
    have h₁ : d.model.C b = (optimal A).model.C b := by
      change A.C b - d.amount b • (1 : E →L[ℂ] E) = A.C b - (optimal A).amount b • (1 : E →L[ℂ] E)
      rw [he]
      rfl
    rw [← h₁] at hc
    rw [h v hc,norm_zero] at hv
    exact zero_ne_one hv
  · intro h
    apply kernel_zero
    intro x hx
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr h) (sq_pos_of_pos (norm_pos_iff.mpr hx)))
      (residual d (optimal A) b x)

theorem full_chart_iff (c : ℝ) :
    Function.Surjective (chart (canonical d.model) c) ↔
      ∀ᵐ b : ℝ, d.amount b < ground A b := by
  simp only [full_iff,kernel_iff]

theorem optimal_proper (A : Model E) (c : ℝ) :
    ¬ Function.Surjective (chart (canonical (optimal A).model) c) := by
  rw [full_chart_iff]
  intro h
  obtain ⟨b,hb⟩ := h.exists
  exact lt_irrefl (ground A b) hb

#print axioms kernel_iff
#print axioms full_chart_iff
#print axioms optimal_proper

end ADM.Gowdy.VolumeCost
