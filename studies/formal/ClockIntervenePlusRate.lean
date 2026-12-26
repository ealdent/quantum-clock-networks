import Formal.ClockIntervenePlusMeasure

/-! The pass probability is the trace of the retained branch. Include zero pass probability and all normalization checks. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Internal
open scoped Classical
variable {A B O : Type} {m : ℕ}
namespace Filter
open scoped Classical
variable {I : Type}
variable [Fintype I] [Fintype A]

def rate (r : Table (I × A)) := (total (reduced r)).re

theorem measured (r : Table (I × A)) : weight r (yes I A) = total (reduced r) := by
  simp only [weight,yes,tensor,withProgram,diagOne,Fintype.sum_prod_type,total,reduced,
    plus,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_comm _ _

theorem interval [Nonempty I] {r : Table (I × A)} (s : State r) :
    0 ≤ rate r ∧ rate r ≤ 1 := by
  rw [rate,← measured]
  refine ⟨positive_trace s allowed.yes,?_⟩
  have h := positive_trace s allowed.no
  have a : weight r (diagOne - yes I A) = weight r diagOne - weight r (yes I A) := by
    simp only [weight,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have b : weight r diagOne = 1 := by simpa [weight,diagOne,total] using s.one
  rw [a,b,sub_re,one_re] at h
  exact sub_nonneg.mp h

omit [Fintype I] in
theorem real_trace {ρ : Table A} (h : Positive ρ) : ((total ρ).re:ℂ) = total ρ := by
  obtain ⟨D,b,f,w⟩ := h
  simp only [total,w,mul_conj,re_sum,ofReal_re,ofReal_sum]

omit [Fintype I] in
theorem zero_trace {ρ : Table A} (h : Positive ρ) (u : (total ρ).re = 0) :
    ρ = 0 := by
  rw [total,re_sum] at u
  have z := (sum_eq_zero_iff_of_nonneg (fun i _ => PairTest.diagonal _ h i)).mp u
  funext i j
  have t := entry_bound h i j
  rw [z i (mem_univ _),z j (mem_univ _)] at t
  exact norm_eq_zero.mp (by linarith [norm_nonneg (ρ i j)])

theorem divide {r : Table (I × A)} (s : State r) :
    ∃ σ : Table A, State σ ∧
      (∀ L : A → ℝ, Invariant (fun x => L x.2) r → Invariant L σ) ∧
      (∀ i j, reduced r i j = (rate r:ℂ) * σ i j) := by
  have a := positive s.gram
  by_cases h : rate r = 0
  · refine ⟨right r,right_state s,?_,?_⟩
    · intro L v i j ne
      exact sum_eq_zero fun k _ => v (k,i) (k,j) ne
    intro i j
    rw [h,ofReal_zero,zero_mul]
    exact congrFun (congrFun (zero_trace a h) i) j
  have p : 0 ≤ rate r := by
    unfold rate total
    rw [re_sum]
    exact sum_nonneg fun _ _ => PairTest.diagonal _ a _
  have e : (rate r : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
  refine ⟨fun i j => ((rate r)⁻¹ : ℝ) * reduced r i j,
    ⟨?_,scale_pos a (inv_nonneg.mpr p)⟩,?_,?_⟩
  · rw [total,← mul_sum,ofReal_inv,show ∑ i, reduced r i i = (rate r:ℂ) from
      (real_trace a).symm,inv_mul_cancel₀ e]
  · intro L v i j ne
    simp only [preserves v _ _ ne,mul_zero]
  intro i j
  rw [ofReal_inv,← mul_assoc,mul_inv_cancel₀ e,one_mul]

omit [Fintype I] [Fintype A] in
theorem returns [NeZero m] (ρ : Table A) :
    reduced (prepare m false false ρ) = ρ := by
  have e : (Fintype.card (Question m) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  funext i j
  simp only [prepare,coherent,tensor,withProgram,plus,reduced,sum_const,card_univ,
    nsmul_eq_mul]
  field_simp

omit [Fintype I] in
theorem always [NeZero m] {ρ : Table A} (s : State ρ) :
    rate (prepare m false false ρ) = 1 := by rw [rate,returns,s.one,one_re]

omit [Fintype I] [Fintype A] in
theorem retained [NeZero m] (ρ : Table A) :
    kept (prepare m false false ρ) = prepare m false false ρ := by
  rw [kept,returns,prepare,coherent]

omit [Fintype I] in
theorem clean {R : Table (Question m × A)} (s : State R) :
    ∃ σ : Table A, State σ ∧
      (∀ L : A → ℝ, Invariant (ignoreLabel L) R → Invariant L σ) ∧
      ∀ x y, applyBoth R x y = (rate R:ℂ) * prepare m false false σ x y := by
  obtain ⟨σ,a,b,c⟩ := divide s
  refine ⟨σ,a,b,fun x y => ?_⟩
  rw [two_tests,kept,prepare,coherent]
  simp only [tensor,withProgram,c]
  ring

end Filter
end Internal
end Decision

end ClockNetwork.Intervene.Visibility
