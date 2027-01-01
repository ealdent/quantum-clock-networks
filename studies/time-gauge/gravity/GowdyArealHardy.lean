import GowdyArealHardySharp

/-! # The positive-energy clock has genuinely unsharp effects

The quantitative bound concerns one effect of the compressed observable.
The finite-band witness gives the exact lower bound for a Borel event.
Bounded Borel events suffice for every strictly smaller lower bound. -/

noncomputable section
namespace ADM.Gowdy.ArealHardy
open History MeasureTheory Set Filter ArealEnergy ArealFourier ArealWindow
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem defect_le_opNorm {S : Set ℝ} (hS : MeasurableSet S) {x : Kin E} (hn : ‖x‖ = 1) :
    (⟪x,compress hS x - compress hS (compress hS x)⟫_ℂ).re ≤
      ‖compress (E := E) hS - (compress hS).comp (compress hS)‖ := by
  let D := compress (E := E) hS - (compress hS).comp (compress hS)
  change (⟪x,D x⟫_ℂ).re ≤ ‖D‖
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
    rw [hn,one_mul]
    exact (D.le_opNorm x).trans_eq (by rw [hn,mul_one])))

variable [Nontrivial E]

theorem operator_gap :
    ∃ (S : Set ℝ) (hS : MeasurableSet S),
      1/16 ≤ ‖compress (E := E) hS - (compress hS).comp (compress hS)‖ := by
  obtain ⟨v,hv⟩ := unit_value (E := E)
  obtain ⟨S,hS,h⟩ := packet_defect hv
  exact ⟨S,hS,h.trans (defect_le_opNorm hS ((packet_norm v).trans hv))⟩

theorem bounded_operator_gap {c : ℝ} (hc : c < 1/16) :
    ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧
      c < ‖compress (E := E) hS - (compress hS).comp (compress hS)‖ := by
  obtain ⟨x,hx,hn⟩ := positive_unit (E := E)
  obtain ⟨S,hS,hb,h⟩ := bounded_defect hx hn hc
  exact ⟨S,hS,hb,h.trans_le (defect_le_opNorm hS hn)⟩

theorem exists_negative :
    ∃ x : Kin E, Positive x ∧ ‖x‖ = 1 ∧
      ∃ (S : Set ℝ) (hS : MeasurableSet S), Bornology.IsBounded S ∧
        ¬Positive (fourier (event hS (fourier.symm x))) := by
  obtain ⟨x,hx,hn⟩ := positive_unit (E := E)
  obtain ⟨S,hS,hb,h,_⟩ := bounded_nonprojective hx hn
  exact ⟨x,hx,hn,S,hS,hb,h⟩

theorem not_projection_valued :
    ¬∀ (S : Set ℝ) (hS : MeasurableSet S) (x : Kin E),
      Positive x → compress hS (compress hS x) = compress hS x := by
  obtain ⟨x,hx,hn⟩ := positive_unit (E := E)
  obtain ⟨S,hS,_,_,h⟩ := bounded_nonprojective hx hn
  exact fun hi => h (hi S hS x hx)

#print axioms defect_le_opNorm
#print axioms operator_gap
#print axioms bounded_operator_gap
#print axioms exists_negative
#print axioms not_projection_valued

end ADM.Gowdy.ArealHardy
