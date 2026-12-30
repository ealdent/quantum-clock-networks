import ModularTime.SliceModulus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
variable {z w : ℂ} {x y a d : ℝ}

def ray (z : ℂ) := phase z.arg

theorem unit (z) : ‖ray z‖ = 1 := modulus _

theorem polar (z) : (↑‖z‖ : ℂ)*ray z = z := Complex.norm_mul_exp_arg_mul_I z

theorem polar_unique (z w : ℂ) (h : 0 < ‖z‖) (e : (↑‖z‖ : ℂ)*w = z) :
    ray z = w :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne') ((polar z).trans e.symm)

theorem ray_one : ray 1 = 1 := by simp [ray, phase]

theorem ray_mul (p : 0 < ‖z‖) (q : 0 < ‖w‖) : ray (z*w) = ray z*ray w := by
  apply polar_unique
  · rw [norm_mul]
    positivity
  rw [norm_mul,Complex.ofReal_mul,mul_mul_mul_comm,polar,polar]

theorem ray_conj (z : ℂ) (p : 0 < ‖z‖) : ray (conj z) = conj (ray z) := by
  apply polar_unique
  · rwa [Complex.norm_conj]
  rw [Complex.norm_conj,← Complex.conj_ofReal ‖z‖,← map_mul,polar]

theorem remove {z w : ℂ} (u : ‖w‖ = 1) :
    ‖z*conj w-1‖ = ‖z-w‖ := by
  rw [show z*conj w-1 = (z-w)*conj w by rw [sub_mul,Complex.mul_conj',u];simp,
    norm_mul,Complex.norm_conj,u,mul_one]

theorem diff (z w : ℂ) : ‖z‖ * ‖ray z - ray w‖ ≤ 2*‖z-w‖ := by
  calc
    _ = ‖(↑‖z‖:ℂ)*(ray z-ray w)‖ := by simp
    _ = ‖z-w + ((↑‖w‖:ℂ)-↑‖z‖)*ray w‖ := by
      rw [mul_sub,polar,sub_mul,polar]
      congr 1
      ring
    _ ≤ _ := (norm_add_le _ _).trans (by
      rw [norm_mul,unit,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
      linarith [abs_norm_sub_norm_le z w])

theorem normalized (ha : 0 < a) (p : a ≤ ‖z‖) (e : ‖z-w‖ ≤ a*d) :
    ‖ray z - ray w‖ ≤ 2*d := by
  apply le_of_mul_le_mul_left _ ha
  exact (mul_le_mul_of_nonneg_right p (norm_nonneg _)).trans ((diff _ _).trans (by linarith))

theorem arc {x : ℝ} (hx : |x| ≤ π) : |x| ≤ π/2 * ‖phase x - 1‖ := by
  have e : ‖phase x-1‖^2 = 2-2*cos x := by
    rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,modulus,
      Complex.normSq_one,map_one,mul_one,phase,Complex.exp_ofReal_mul_I_re]
    norm_num
  have t := cos_le_one_sub_mul_cos_sq hx
  have w : 0 < π^2 := by positivity
  field_simp at t
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
  rw [sq_abs,mul_pow,div_pow,e]
  linarith

theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  rw [phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,phase,
    Complex.ofReal_neg,neg_mul,mul_neg]

theorem turn_back (x : ℝ) : phase x * conj (phase x) = 1 := by
  rw [Complex.mul_conj',modulus]
  simp

theorem step_arc {z : ℂ} (u : ‖z‖ = 1) :
    ∃ r, phase r = z ∧ |r| ≤ π/2 * ‖z-1‖ := by
  have e : phase z.arg = z := by simpa [u,ray] using polar z
  exact ⟨z.arg,e,by simpa [e] using arc (Complex.abs_arg_le_pi z)⟩
end
end ModularTime.Slices
