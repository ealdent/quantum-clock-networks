import ModularTime.Eight

/-! A simultaneous matrix equality, for every seed. -/
namespace ModularTime.Eight
open Real Finset Returns
open scoped ComplexConjugate
noncomputable section
variable {t s : ℝ}

def E (a : ℝ) : Fin 3 → ℝ := ![0,1,a]

def observe (R : Fin 3 → Fin 3 → ℂ) (a t : ℝ) (j l : Fin 3) :=
  R j l * phase ((E a j - E a l)*t)

theorem mk (j : Fin 3) (i : Index) :
    phase (E (√2) j*T i) = phase (E (-√2) j*S i) := by
  have a : phase (T i) = phase (S i) := congrArg Prod.fst (match_all i)
  have b : phase (√2*T i) = phase (-√2*S i) := congrArg Prod.snd (match_all i)
  fin_cases j <;> simp [E,a,b]

theorem fixed (R : Fin 3 → Fin 3 → ℂ) (i : Index) :
    observe R (√2) (T i) = observe R (-√2) (S i) := by
  funext j l
  simp only [observe,add_mul,neg_mul,sub_eq_add_neg,phase_add,phase_neg,mk]

theorem zero_gap (j l : Fin 3) (q : l < j) :
    ∑ i, phase ((E (√2) j-E (√2) l)*T i) = 0 := by
  apply moments
  fin_cases j <;> fin_cases l <;> norm_num [E] at *

theorem vanishes (j l : Fin 3) (q : j ≠ l) :
    ∑ i, phase ((E (√2) j-E (√2) l)*T i) = 0 := by
  rcases q.lt_or_gt with h|h
  · have z := congrArg (starRingEnd ℂ) (zero_gap l j h)
    rw [map_sum,map_zero] at z
    simp_rw [← phase_neg,← neg_mul,neg_sub] at z
    exact z
  exact zero_gap _ _ h

theorem mean (R : Fin 3 → Fin 3 → ℂ) (j l : Fin 3) :
    (∑ i, observe R (√2) (T i) j l) / 8 = if j = l then R j l else 0 := by
  unfold observe
  rw [← mul_sum]
  by_cases e : j = l
  · have z : phase 0 = 1 := by simp [phase]
    simp [e,z,Index,Bit]
  rw [if_neg e,vanishes _ _ e,mul_zero,zero_div]

/-- The mean may have simple spectrum. Extra copies can be shifted
by any other marked pair of times. -/
theorem same_both (R : Fin 3 → Fin 3 → ℂ) (p q : ℤ) :
    (∀ i, observe R (√2) (T i+u p q) = observe R (-√2) (S i+v p q)) ∧
    (∀ j l, (∑ i, observe R (√2) (T i+u p q) j l) / 8 = if j = l then R j l else 0) := by
  have h := (equal (t := u p q) (s := v p q)).mpr ⟨p,q,rfl,rfl⟩
  have z (j : Fin 3) : phase (E (√2) j*u p q) = phase (E (-√2) j*v p q) := by
    have a : phase (u p q) = phase (v p q) := congrArg Prod.fst h
    have b : phase (√2*u p q) = phase (-√2*v p q) := congrArg Prod.snd h
    fin_cases j <;> simp [E,a,b]
  constructor
  · intro i
    funext j l
    simp only [observe,mul_add,add_mul,neg_mul,sub_eq_add_neg,phase_add,phase_neg,mk,z]
  intro j l
  have t : (∑ i, observe R (√2) (T i+u p q) j l) / 8 =
      ((∑ i, observe R (√2) (T i) j l) / 8) * phase ((E (√2) j-E (√2) l)*u p q) := by
    simp only [observe,mul_add,phase_add,← mul_assoc,← sum_mul]
    ring
  rw [t,mean]
  by_cases e : j = l <;> simp [e,show phase 0 = 1 by simp [phase]]

end
end ModularTime.Eight
