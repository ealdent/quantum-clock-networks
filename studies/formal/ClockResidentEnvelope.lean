import Formal.ClockResidentUnconditional

/-! An exact converse to the single-address bound when only mask
distance and the one reading are constrained. An extra register may
even give a fixed pattern. The example does not in general respect
the lamp and mark calibration of the original notebook. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Parity
open Finset
variable {n : ℕ} (s : Port n) (z : Point n)

def blend (a b : ℂ) (w : Point n) := a * basis z w + b * s.O (basis z) w

theorem away (w : Point n) (h : ¬ Cell.One w.1 z.1) : s.O (basis z) w = 0 := by
  have ne (x : Bool) : s.target x w ≠ z :=
    fun k => h ⟨s.index w.1,(congrArg Prod.fst k).symm⟩
  simp [Port.O,basis,ne]

theorem moved_mass : Law.mass (s.O (basis z)) = 1 := by
  have v : Law.mass (basis z) = 1 := by simp [Law.mass,basis,apply_ite Complex.normSq]
  apply Complex.ofReal_injective
  rw [← Law.norm,← s.symmetric,s.square,Law.norm,v]

theorem blend_mass (a b : ℂ) :
    Law.mass (blend s z a b) = Complex.normSq a + Complex.normSq b := by
  have each (w : Point n) : Complex.normSq (blend s z a b w) =
      (if w = z then Complex.normSq a else 0) +
      Complex.normSq b * Complex.normSq (s.O (basis z) w) := by
    by_cases e : w = z
    · subst w
      rw [blend,away s z z (Cell.different _)]
      simp [basis]
    · simp [blend,show basis z w = 0 from if_neg e,e]
  rw [Law.mass]
  simp only [each,sum_add_distrib,← mul_sum,show (∑ w, Complex.normSq (s.O (basis z) w)) = 1 from moved_mass s z]
  simp

theorem blend_near (a b : ℂ) :
    neighbours (fun _ : Unit => blend s z a b) (fun _ => z.1) = Complex.normSq b := by
  have each (w : Point n) :
      (if Cell.One w.1 z.1 then Complex.normSq (blend s z a b w) else 0) =
        Complex.normSq b * Complex.normSq (s.O (basis z) w) := by
    by_cases h : Cell.One w.1 z.1
    · have ne : w ≠ z := by rintro rfl; exact Cell.different _ h
      simp [h,blend,show basis z w = 0 from if_neg ne]
    · rw [if_neg h,away s z w h]
      simp
  simp only [neighbours,each,← mul_sum,show (∑ w, Complex.normSq (s.O (basis z) w)) = 1 from moved_mass s z]
  simp

theorem blend_plus (a b : ℂ) :
    s.plus (blend s z a b) = blend s z ((a+b)/2) ((a+b)/2) := by
  have lin : s.O (blend s z a b) =
      fun w => a*s.O (basis z) w + b*s.O (s.O (basis z)) w := by
    funext w
    simp only [Port.O,blend]
    ring
  rw [s.square] at lin
  funext w
  rw [Port.plus,lin]
  simp only [blend]
  ring

theorem fill (e p : ℝ) (he : e ≤ 1/2) (h : (p-1/2)^2 ≤ e*(1-e)) :
    ∃ f : Unit → V n, mass f = 1 ∧ neighbours f (fun _ => z.1) = 1-e ∧ plus s f = p := by
  let b := Real.sqrt (1-e)
  let x := (p-1/2)/b
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have bb : b^2 = 1-e := Real.sq_sqrt (by linarith)
  have v : x*b = p-1/2 := div_mul_cancel₀ _ hb.ne'
  have hx : 0 ≤ e - x^2 := by
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hb)
    rw [← mul_pow,v,bb]
    exact h
  let a : ℂ := ⟨x,Real.sqrt (e-x^2)⟩
  have ha : Complex.normSq a = e := by
    simp only [a,Complex.normSq_apply]
    nlinarith [Real.sq_sqrt hx]
  refine ⟨fun _ => blend s z a b,?_,?_,?_⟩
  · simp [mass,blend_mass,ha,Complex.normSq_ofReal,← sq,bb]
  · rw [blend_near,Complex.normSq_ofReal,← sq,bb]
  · simp only [plus,blend_plus,blend_mass]
    simp [Complex.normSq_apply,a]
    nlinarith [Real.sq_sqrt hx]

end ClockNetwork.Resident.Ring.Parity
