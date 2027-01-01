import GowdyArealGapNorm

/-! # Quantitative obstruction for the two-channel clock -/

noncomputable section
namespace ADM.Gowdy.ArealGap
open Filter History MeasureTheory ArealEnergy ArealFourier ArealHardy ArealCovariant
open ArealHilbert (mass_pos)
open ArealReadout (position position_ae)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem envelope_gap {y : Kin E} (hy : Positive y) (hn : ‖y‖ = 1)
    {c : ℝ} (hc : c < 1/16) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧
      ∀ g : Bool → Weyl.H, ‖g true‖^2 + ‖g false‖^2 = 1 →
        ‖prepare g y‖ = 1 ∧
        c < (⟪prepare g y,effect hS (prepare g y) -
          effect hS (effect hS (prepare g y))⟫_ℂ).re := by
  obtain ⟨S,hS,hb,h⟩ := bounded_defect hy hn hc
  rw [compress_defect hS hy] at h
  exact ⟨S,hS,hb,fun _ hg => ⟨(prepare_norm hg y).trans ((congrArg norm (pos_eq hy)).trans hn),
    h.trans_eq (effect_defect_mean hS hg hy).symm⟩⟩

variable [Nontrivial E]

theorem bounded_gap {c : ℝ} (hc : c < 1/16) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧
      c < ‖effect (E := E) hS - (effect hS).comp (effect hS)‖ := by
  obtain ⟨S,hS,hb,h⟩ := bounded_operator_gap (E := E) hc
  exact ⟨S,hS,hb,h.trans_eq (defect_norm_eq hS).symm⟩

theorem gap :
    ∃ (S : Set ℝ) (hS : MeasurableSet S),
      1/16 ≤ ‖effect (E := E) hS - (effect hS).comp (effect hS)‖ := by
  obtain ⟨S,hS,h⟩ := operator_gap (E := E)
  exact ⟨S,hS,h.trans_eq (defect_norm_eq hS).symm⟩

theorem not_projection_valued :
    ¬∀ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S →
      (effect (E := E) hS).comp (effect hS) = effect hS := by
  obtain ⟨S,hS,hb,h⟩ := bounded_gap (E := E) (c := 0) (by norm_num)
  intro he
  rw [he S hS hb,sub_self] at h
  have hz : ‖(0 : Packet E →L[ℂ] Packet E)‖ = 0 := ContinuousLinearMap.opNorm_zero
  exact h.ne' hz

#print axioms envelope_gap
#print axioms bounded_gap
#print axioms gap
#print axioms not_projection_valued

end ADM.Gowdy.ArealGap
