import ClockFlow.ShiftMatching

/-! A resident may detect a relative change while being unable to
attribute it to either of the two clocks. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
variable {I D J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {U V A B R : Operator I} {i j : I} {e : D → I → ℂ} {u v p : I → ℂ}
variable {s : I → ℝ} {r : J → ℝ} {W : Operator (I × J)} {t : ℝ}

theorem phase_add (t x y : ℝ) : phase t (x+y)=phase t x*phase t y := by
  simp only [phase,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_neg (t x : ℝ) : phase (-t) x=phase t (-x) := by
  rw [phase,phase,neg_mul,mul_neg]

theorem factor_lr (s : I → ℝ) (r : J → ℝ) (t : ℝ) :
    diagonal (left s t) = diagonal (right r (-t)) *
      diagonal (fun i : I × J => phase t (s i.1+r i.2)) := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [left,right,phase_neg,← phase_add]
  congr 1
  ring

theorem opposite (n : 0 ≤ W) (w : W ∈ symmetries (charges (total s r))) (t : ℝ) :
    normalizedSame (charges (total s r)) W (diagonal (left s t)) (diagonal (right r (-t))) := by
  have u := diag_allowed (total s r) (u:=left s t) (fun _ => phase_length _ _)
  have v := diag_allowed (total s r) (u:=right r (-t)) (fun _ => phase_length _ _)
  rw [normalized_criterion u v n w,linear_criterion u v n w,factor_lr s r t,
    ← Matrix.mul_assoc,before v.1,Matrix.one_mul,hidden_diagonal]
  intro i j e _
  have h := e ()
  rw [total,total,Complex.ofReal_inj] at h
  rw [h]

theorem same_even_controlled (n : 0 ≤ W) (w : W ∈ symmetries (charges (total s r))) (t : ℝ) :
    normalizedAny (charges (total s r)) W (diagonal (left s t)) (diagonal (right r (-t))) ↔
      ∀ j : I × J, W j j≠0 → phase t (s j.1+r j.2)=1 := by
  rw [router_test (u:=left s t) (v:=right r (-t)) (fun _ => phase_length _ _) (fun _ => phase_length _ _) n w]
  have x (i : I × J) : left s t i=right r (-t) i ↔ phase t (s i.1+r i.2)=1 := by
    have a : phase t (r i.2)≠0 := norm_ne_zero_iff.mp (by rw [phase_length]; exact one_ne_zero)
    rw [left,right,phase_neg,← mul_left_inj' a,← phase_add,← phase_add,neg_add_cancel]
    simp [phase]
  simp only [x]
  constructor
  · exact fun h j => h j j (fun _ => rfl)
  intro h i j y q
  have a := y ()
  rw [total,total,Complex.ofReal_inj] at a
  rw [a,h j q]

end ClockFlow.Shifts
