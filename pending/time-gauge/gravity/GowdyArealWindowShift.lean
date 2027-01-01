import GowdyArealWindowBase
import GowdyWeylAction

/-! # Translation of an event under a shift, phase and fibre isometry

Only the almost-everywhere norm relation is needed for transport of
position probabilities. The phase has no effect. -/

noncomputable section
namespace ADM.Gowdy.ArealWindow
open History MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 210000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {S T : Set ℝ}

theorem event_translate (hS : MeasurableSet S) (a : ℝ) {x y : Kin E}
    (h : ∀ᵐ p : ℝ, ‖y p‖ = ‖x (p-a)‖) :
    ‖event hS y‖ =
      ‖event (hS.preimage (show Measurable (fun p : ℝ => p+a) from
        (continuous_id.add continuous_const).measurable)) x‖ := by
  have hT : MeasurableSet ((fun p : ℝ => p+a) ⁻¹' S) :=
    hS.preimage (continuous_id.add continuous_const).measurable
  have hn : ∀ᵐ p : ℝ, ‖event hS y p‖ = ‖shift a (event hT x) p‖ := by
    filter_upwards [event_ae hS y,h,shift_ae a (event hT x),
      Weyl.shift_ae a (event_ae hT x)] with p hy hp ht hx
    rw [hy,ht,hx]
    have hi : p-a ∈ (fun q : ℝ => q+a) ⁻¹' S ↔ p ∈ S := by simp
    by_cases hs : p ∈ S
    · rw [indicator_of_mem hs,indicator_of_mem (hi.mpr hs),hp]
    rw [indicator_of_notMem hs,indicator_of_notMem (mt hi.mp hs)]
  rw [← (shift a).norm_map (event hT x)]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ hp => hp.le)))
    (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ hp => hp.ge)))

theorem event_phase (hS : MeasurableSet S) (a : ℝ) (f : ℝ → ℝ) (V : Op E) {x y : Kin E}
    (h : ∀ᵐ p : ℝ, y p = Weyl.phase (f p) • V (x (p-a))) :
    ‖event hS y‖ =
      ‖event (hS.preimage (show Measurable (fun p : ℝ => p+a) from
        (continuous_id.add continuous_const).measurable)) x‖ := by
  apply event_translate hS a
  filter_upwards [h] with p hp
  rw [hp,norm_smul,Weyl.phase_norm,one_mul,V.norm_map]

#print axioms event_translate
#print axioms event_phase

end ADM.Gowdy.ArealWindow
