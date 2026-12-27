import Frontiers.time_gauge.extensions.Bands

/-! A sharp bound on every effect's response. Compare two inputs in the same
energy block with opposite signs on the middle component. -/
namespace SizeTest
open Complex Matrix SizeRead
open scoped ComplexOrder
noncomputable section

def arms : Joint := Pi.single hi 1 + Pi.single back 1
def kick (t : ℂ) : Joint := Pi.single mid t

theorem star_single (j : Pair) (z : ℂ) :
    star (Pi.single j z : Joint) = Pi.single j (star z) := by
  funext i
  by_cases h : i = j
  · subst i; simp
  simp [h]

theorem test_mass (t : ℂ) :
    star (arms + kick t) ⬝ᵥ (arms + kick t) = 2 + (‖t‖:ℂ)^2 := by
  have hb : hi ≠ back := by decide
  have bm : back ≠ mid := by decide
  simp only [arms,kick,star_add,star_single,add_dotProduct,single_dotProduct,
    Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hb,Pi.single_eq_of_ne hb.symm,
    Pi.single_eq_of_ne bm,Pi.single_eq_of_ne bm.symm,Pi.single_eq_of_ne apart,
    Pi.single_eq_of_ne apart.symm,star_one,add_zero,zero_add,one_mul,star_def,conj_mul']
  ring

theorem conjugate_form {E : Test} (h : E.IsHermitian) (w z : Joint) :
    (star w ⬝ᵥ E *ᵥ z).re = (star z ⬝ᵥ E *ᵥ w).re := by
  rw [Matrix.star_dotProduct,star_mulVec,h.eq,star_def,conj_re,dotProduct_mulVec]

theorem difference {E : Test} (h : Allowed E) (t : ℂ) :
    form E (arms + kick t) - form E (arms - kick t) = 4 * (star t * gain E).re := by
  have v : star (kick t) ⬝ᵥ E *ᵥ arms = star t * gain E := by
    rw [kick,star_single,single_dotProduct]
    simp [mulVec,dotProduct_add,arms,dotProduct_single,gain]
  simp only [form,star_add,star_sub,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,add_re,sub_re,conjugate_form h.yes.isHermitian arms (kick t),v]
  ring

theorem probe {E : Test} (h : Allowed E) {t : ℂ} (e : ‖t‖ = Real.sqrt 2) :
    (star t * gain E).re ≤ 1 := by
  have r : weight (arms + kick t) = 4 := by
    rw [← norm_weight,test_mass,e,← ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have b := (form_bounds h (arms + kick t)).2
  linarith [difference h t,(form_bounds h (arms - kick t)).1]

theorem gain_le {E : Test} (h : Allowed E) : ‖gain E‖ ≤ Real.sqrt 2 / 2 := by
  let z := gain E
  let t := (Real.sqrt 2 : ℂ) * rotor z.arg
  have n : ‖t‖ = Real.sqrt 2 := by
    unfold t
    rw [norm_mul,rotor_unit,mul_one,norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have p : star t * z = ((Real.sqrt 2 * ‖z‖ : ℝ):ℂ) := by
    have a : (‖z‖ : ℂ) * rotor z.arg = z := by
      rw [rotor,mul_comm I,norm_mul_exp_arg_mul_I]
    change star ((Real.sqrt 2 : ℂ) * rotor z.arg) * z = _
    rw [star_mul',← rotor_neg,ofReal_mul]
    have e : star (Real.sqrt 2:ℂ) = Real.sqrt 2 := by simp
    rw [e]
    calc
      _ = (Real.sqrt 2 : ℂ) * rotor (-z.arg) * ((‖z‖ : ℂ) * rotor z.arg) := by rw [a]
      _ = _ := by rw [mul_mul_mul_comm,← rotor_add,neg_add_cancel,rotor,ofReal_zero,
                    mul_zero,exp_zero,mul_one]
  have b : (star t * z).re ≤ 1 := probe h n
  rw [p,ofReal_re] at b
  change ‖z‖ ≤ _
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end
end SizeTest
