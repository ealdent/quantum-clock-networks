import ClockFlow.Polar
import ClockFlow.Alternating

/-! Sharp intrinsic commutator bound. The normalized response is
twice the physical one. The unitary rephasing preserves norms. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E ≃ₗᵢ[ℝ] E} {a b x y : E} {i j k : ℤ}

namespace Polar
variable {P : Polar E}

def quiet (P : Polar E) (a b : E) := ∀ n : ℤ, 0 ≤ n → P.probe a b n = 0

theorem quiet_iff : P.quiet a b ↔ silent P.U (doublet P.U a) (P.tune b) := by
  constructor
  · intro h j p
    have f := P.reading a b (j-1)
    rw [h _ (by omega),mul_zero,sub_add_cancel,← inner_add_right,← doublet_at] at f
    exact f.symm
  intro h n p
  have f := P.reading a b n
  rw [← inner_add_right,← doublet_at,h _ (by omega)] at f
  exact (mul_eq_zero.mp f).resolve_left two_ne_zero

theorem adjacent (P : Polar E) (a b : E) :
    2 * P.probe a b (-1) = inner ℝ (P.tune b) (doublet P.U a) := by
  simpa only [neg_add_cancel,zero_add,origin,doublet,inner_add_right] using P.reading a b (-1)

theorem tune_norm (P : Polar E) (b : E) : ‖P.tune b‖ = ‖b‖ := by
  rw [tune,P.U.norm_map,P.phase.norm_map]

theorem onto (P : Polar E) (x : E) : ∃ b, P.tune b = x :=
  ⟨P.phase.symm (P.U.symm x),by rw [tune,P.phase.apply_symm_apply,P.U.apply_symm_apply]⟩

variable [CompleteSpace E]

theorem quiet.matching (s : P.quiet a b) :
    2*P.probe a b (-1) = inner ℝ (P.tune b) (fresh P.U a) :=
  (P.adjacent a b).trans (quiet_iff.mp s).reduce

theorem quiet.bound (s : P.quiet a b) :
    |P.probe a b (-1)| ≤ ‖b‖*‖a‖/2 := by
  have t := (abs_real_inner_le_norm (P.tune b) (fresh P.U a)).trans
    (mul_le_mul_of_nonneg_left fresh_le (norm_nonneg _))
  rw [← s.matching,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),tune_norm] at t
  linarith

theorem quiet.chain (s : P.quiet a b) (v : P.probe a b (-1) ≠ 0) :
    clock P.U (hand P.U a) := by
  apply exhibit
  intro e
  have t := s.matching
  rw [e,inner_zero_right] at t
  exact mul_ne_zero two_ne_zero v t

omit [CompleteSpace E] in
theorem attain (h : clock P.U a) (e : P.tune b = a) :
    P.quiet a b ∧ P.probe a b (-1) = 1/2 := by
  constructor
  · rw [quiet_iff,e]
    intro j p
    rw [doublet_at,inner_add_right,h.out p,h.out (by omega),add_zero]
  have f := P.adjacent a b
  rw [e,doublet,inner_add_right,real_inner_self_eq_norm_sq,h.unit,h.out (by decide)] at f
  linarith

theorem equivalence (P : Polar E) :
    (∃ a b, P.quiet a b ∧ P.probe a b (-1) ≠ 0) ↔
      (∃ a b, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ P.quiet a b ∧ P.probe a b (-1) = 1/2) := by
  constructor
  · rintro ⟨a,b,h,v⟩
    have c := h.chain v
    obtain ⟨x,f⟩ := P.onto (hand P.U a)
    exact ⟨_,x,c.unit,by rw [← P.tune_norm x,f,c.unit],attain c f⟩
  rintro ⟨a,b,_,_,h,v⟩
  exact ⟨a,b,h,by rw [v]; norm_num⟩

end Polar
end ClockFlow.Arrow
