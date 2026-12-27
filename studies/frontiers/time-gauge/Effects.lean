import Frontiers.time_gauge.extensions.Detector
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! All binary effects on two copies that conserve additive rest energy.
Keep the unnormalised quadratic form separate from the Born probability. -/
namespace SizeTest
open Complex Matrix Finset SizeRead
open scoped ComplexOrder
noncomputable section

abbrev Test := Matrix Pair Pair ℂ
def back : Pair := (2,0)
def sector (i : Pair) : ℕ := i.1.val + i.2.val
def block (E : Test) := ∀ i j, sector i ≠ sector j → E i j = 0

structure Allowed (E : Test) : Prop where
  yes : E.PosSemidef
  no : (1-E).PosSemidef
  conserve : block E

def form (E : Test) (w : Joint) := (star w ⬝ᵥ E *ᵥ w).re
def prob (E : Test) (a : Triple) := form E (joint a) / mass a ^ 2

theorem norm_weight (w : Joint) : (star w ⬝ᵥ w).re = weight w := by
  simp [weight,dotProduct,Complex.re_sum,conj_mul',← ofReal_pow]

theorem form_bounds {E : Test} (h : Allowed E) (w : Joint) :
    0 ≤ form E w ∧ form E w ≤ weight w := by
  have b : 0 ≤ form (1-E) w := h.no.re_dotProduct_nonneg w
  rw [form,sub_mulVec,one_mulVec,dotProduct_sub,sub_re,norm_weight] at b
  exact ⟨h.yes.re_dotProduct_nonneg w,sub_nonneg.mp b⟩

theorem born {E : Test} (h : Allowed E) {a : Triple} (ha : a ≠ 0) :
    0 ≤ prob E a ∧ prob E a ≤ 1 ∧ prob E a + prob (1-E) a = 1 := by
  obtain ⟨n,b⟩ := form_bounds h (joint a)
  rw [joint_mass] at b
  have m := pow_pos (mass_pos ha) 2
  refine ⟨div_nonneg n m.le,(div_le_one m).mpr b,?_⟩
  rw [prob,prob,← add_div,form,form,sub_mulVec,one_mulVec,dotProduct_sub,sub_re,norm_weight,
    joint_mass,add_sub_cancel,div_self m.ne']

theorem prob_scale (E : Test) (a : Triple) {z : ℂ} (n : z ≠ 0) :
    prob E (z • a) = prob E a := by
  have e : joint (z • a) = z^2 • joint a := by
    funext i
    simp only [joint,Pi.smul_apply,smul_eq_mul]
    ring
  have m : mass (z • a) = ‖z‖^2 * mass a := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,norm_mul]
    ring
  rw [prob,prob,e,m,form,form,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,star_def,conj_mul',← ofReal_pow,mul_re,ofReal_re,
    ofReal_im,zero_mul,sub_zero,norm_pow,mul_pow]
  exact mul_div_mul_left _ _ (by positivity)

theorem prob_cont (E : Test) {a : Triple} (n : a ≠ 0) : ContinuousAt (prob E) a := by
  apply ContinuousAt.div _ (cont_mass.pow 2).continuousAt (pow_ne_zero _ (mass_pos n).ne')
  simp only [form,joint,mulVec,dotProduct,Pi.star_apply]
  fun_prop

end
end SizeTest
