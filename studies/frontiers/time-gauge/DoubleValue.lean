import Frontiers.time_gauge.extensions.AddSector

/-! Read two matrix elements with a difference of binary probabilities.
Their signs are independently selectable. -/
namespace SizeTest
open Complex Matrix SizeRead
open scoped ComplexOrder
noncomputable section

theorem ray_value (A : Test) (w : Joint) : expect (ray w) A = form A w := by
  rw [expect,ray,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,form]

theorem real_scale (A : Test) (r : ℝ) (w : Joint) :
    form A ((r:ℂ) • w) = r^2 * form A w := by
  rw [form,form,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,star_def,conj_ofReal,← ofReal_mul,
    mul_re,ofReal_im,ofReal_re]
  ring

theorem polar {A : Test} (a : A.IsHermitian) (w z : Joint) :
    form A (w + z) - form A (w - z) = 4 * (star z ⬝ᵥ A *ᵥ w).re := by
  have e := conjugate_form a w z
  simp only [form,star_add,star_sub,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,add_re,sub_re]
  linarith

theorem beam_difference {A : Test} (a : A.IsHermitian) (v : ℂ) :
    form A (beam v) - form A (beam (-v)) = Real.sqrt 2 * (star v * gain A).re := by
  let t := (Real.sqrt 2:ℂ) * v
  have e : star (kick t) ⬝ᵥ A *ᵥ arms = star t * gain A := by
    rw [kick,star_single,single_dotProduct]
    simp [mulVec,dotProduct_add,arms,dotProduct_single,gain]
  have k : kick (-t) = -kick t := by
    ext i
    by_cases h : i = mid
    · subst i; simp [kick]
    simp [kick,h]
  rw [beam,beam,mul_neg,← ofReal_ofNat (n:=2),← ofReal_inv,k,← sub_eq_add_neg,
    real_scale,real_scale,← mul_sub,polar a,e]
  rw [show star t = (Real.sqrt 2:ℂ) * star v from by simp [t,mul_comm],
    mul_assoc,Complex.mul_re (Real.sqrt 2:ℂ),ofReal_re,ofReal_im]
  ring

theorem wing_difference {A : Test} (a : A.IsHermitian) (j : Fin 3) :
    form A (wing j 1) - form A (wing j (-1)) = 2 * (A (side j) (side j).swap).re := by
  let i := side j
  have k : (Pi.single i.swap (-1:ℂ) : Joint) = -Pi.single i.swap 1 := by
    funext x
    by_cases h : x = i.swap
    · subst x; simp
    simp [h]
  have c : star (Pi.single i.swap 1 : Joint) ⬝ᵥ A *ᵥ Pi.single i 1 = star (A i i.swap) := by
    rw [star_single,single_dotProduct,a.apply]
    simp [mulVec,dotProduct_single]
  rw [wing,wing,k,← sub_eq_add_neg,← ofReal_ofNat (n:=2),← ofReal_div,
    real_scale,real_scale,← mul_sub,polar a,c,star_def,conj_re,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  unfold i
  ring

theorem double_value (A : Test) (j : Fin 3) (v z : ℂ) :
    expect (double j v z) A = form A (beam v) + form A (wing j z) := by
  change expect (ray (beam v) + ray (wing j z)) A = _
  rw [← ray_value,← ray_value,expect,expect,expect,Matrix.mul_add,trace_add,add_re]

theorem double_difference {ρ : LocalState} (h : density ρ)
    {b : Triple} (n : b ≠ 0) (v : ℂ) (j : Fin 3) :
    let A := residue ρ b
    expect (double j v 1) A - expect (double j (-v) (-1)) A =
      2 * (Real.sqrt 2 * (star v * (ρ 1 0 * ρ 1 2)).re +
        (‖ρ 1 j‖^2 - pop b 1 * pop b j)) := by
  have p : (residue ρ b).IsHermitian :=
    (iid_density h).1.isHermitian.sub (middle_density n).1.isHermitian
  dsimp only
  rw [double_value,double_value,add_sub_add_comm,beam_difference p,wing_difference p,
    residue_gain,residue_side h.1.isHermitian,mul_left_comm (star v),two_mul,add_re]
  ring

end
end SizeTest
