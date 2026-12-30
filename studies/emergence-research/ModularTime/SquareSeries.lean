import ModularTime.FourierJet

/-! Fourier expansion of a possible real square on the sample set.
The constant part of the first signal has already been removed. -/
namespace ModularTime.Squares
open Real Finset Set MeasureTheory Returns Unwrap Dates Comparison
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]
abbrev Model (I : Type*) := (I → ℂ) × (I → ℂ) × ℝ
abbrev Modes (I : Type*) := (I × I) ⊕ (I × I) ⊕ I ⊕ Unit
def list (r : I → ℝ) : Modes I → ℝ :=
  Sum.elim (fun p => r p.1+r p.2) (Sum.elim (fun p => r p.1-r p.2) (Sum.elim r (fun _ => 0)))
def coeff (p : Model I) : Modes I → ℂ :=
  Sum.elim (fun i => p.1 i.1*p.1 i.2/2) (Sum.elim (fun i => p.1 i.1 * conj (p.1 i.2)/2)
    (Sum.elim (fun i => -p.2.1 i) (fun _ => -p.2.2)))
def wave (r : I → ℝ) (a : I → ℂ) (t : ℝ) := (dot a (character r t)).re

theorem good (i : Modes I) : ContDiff ℝ 1 (fun p : Model I => coeff p i) := by
  rcases i with i|i|i|i
  all_goals simp only [coeff,Sum.elim_inl,Sum.elim_inr,← Complex.ofRealCLM_apply,
    ← Complex.conjCLE_apply]
  all_goals fun_prop

theorem expansion (r : I → ℝ) (p : Model I) (t : ℝ) :
    jet (list r) (coeff p) 0 t = wave r p.1 t ^ 2 - wave r p.2.1 t - p.2.2 := by
  have a (x : ℂ) : (x*(x/2)+x*(conj x/2)).re = x.re^2 := by
    simp [div_eq_mul_inv];ring
  let z := dot p.1 (character r t)
  have e : (∑ j, coeff p j * character (list r) t j) =
      z*(z/2)+z*(conj z/2)-dot p.2.1 (character r t)-p.2.2 := by
    have add (i j : I) :
        turn ((r i+r j)*t) = character r t i*character r t j := by
      simp [character,turn,add_mul,mul_add,phase_add]
    have sub (i j : I) :
        turn ((r i-r j)*t) = character r t i*conj (character r t j) := by
      simp [character,turn,sub_eq_add_neg,add_mul,mul_add,neg_mul,mul_neg,phase_add,phase_neg]
    simp only [z,dot_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,coeff,list,character,
      Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,add,sub,map_sum,Finset.sum_div,sum_mul,
      mul_sum,map_mul,neg_mul,sum_neg_distrib]
    have zero : turn (0*t) = 1 := by simp [turn,phase]
    simp only [zero,mul_one,← sub_eq_add_neg]
    rw [show ∀ a b c d : ℂ, a+(b+(-c - d)) = a+b-c-d by intros;ring]
    congr 3
    all_goals
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring
  simp only [jet,pow_zero,mul_one,e,Complex.sub_re,a,Complex.ofReal_re,wave,z]

end
end ModularTime.Squares
