import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp

/- **A black hole without quantum corrections.** If one treats spacetime as smooth, the sum over the states of a black hole in the simplest theory of gravity in two dimensions is `C * β ^ (-3/2) * exp (a / β)`. This is a formula from the literature and is taken from there. Then two moments have less and less in common the further they are apart. So there is room for as many moments as one likes. The formula with a finite number of states allows only a limited number. This is the difference between a time without end and a time with a finite number of moments. -/
namespace Disk
open Filter Topology

/-- What two moments at a distance `t` have in common, from the smooth formula. -/
noncomputable def common (a β t : ℝ) : ℝ := (β ^ 2 / (β ^ 2 + t ^ 2)) ^ (3 / 4 : ℝ) * Real.exp (-(a / β * (t ^ 2 / (β ^ 2 + t ^ 2))))

/-- This is the smooth formula at the complex number `β + i t`, divided by the one at `β`, in absolute value. -/
theorem is_common {C a β : ℝ} (hC : 0 < C) (hβ : 0 < β) (t : ℝ) :
    ‖(C : ℂ) * (β + t * Complex.I) ^ (-(3 / 2) : ℂ) * Complex.exp (a / (β + t * Complex.I))‖ / (C * β ^ (-(3 / 2) : ℝ) * Real.exp (a / β)) = common a β t := by
  set z : ℂ := β + t * Complex.I with hz
  have re : z.re = β := by simp [hz]
  have im : z.im = t := by simp [hz]
  have z0 : z ≠ 0 := fun h => by rw [h] at re; simp at re; linarith
  have n : Complex.normSq z = β ^ 2 + t ^ 2 := by rw [Complex.normSq_apply, re, im]; ring
  have s0 : 0 < β ^ 2 + t ^ 2 := by positivity
  have nz : ‖z‖ ^ 2 = β ^ 2 + t ^ 2 := by rw [← Complex.normSq_eq_norm_sq, n]
  have e1 : ‖z ^ (-(3 / 2) : ℂ)‖ = (β ^ 2 + t ^ 2) ^ (-(3 / 4) : ℝ) := by
    have : (-(3 / 2) : ℂ) = ((-(3 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_cpow_real, ← nz, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
    norm_num
  have e2 : ‖Complex.exp (a / z)‖ = Real.exp (a * β / (β ^ 2 + t ^ 2)) := by
    rw [Complex.norm_exp]
    congr 1
    rw [Complex.div_re, re, im, n]
    simp
  have e3 : β ^ (-(3 / 2) : ℝ) = (β ^ 2) ^ (-(3 / 4) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]
    norm_num
  have b2 : 0 < β ^ 2 := by positivity
  rw [norm_mul, norm_mul, e1, e2, e3, Complex.norm_real, Real.norm_of_nonneg hC.le, common, Real.div_rpow b2.le s0.le]
  have x1 : (β ^ 2 + t ^ 2) ^ (-(3 / 4) : ℝ) = ((β ^ 2 + t ^ 2) ^ (3 / 4 : ℝ))⁻¹ := Real.rpow_neg s0.le _
  have x2 : (β ^ 2) ^ (-(3 / 4) : ℝ) = ((β ^ 2) ^ (3 / 4 : ℝ))⁻¹ := Real.rpow_neg b2.le _
  have p1 := Real.rpow_pos_of_pos s0 (3 / 4)
  have p2 := Real.rpow_pos_of_pos b2 (3 / 4)
  have x3 : Real.exp (-(a / β * (t ^ 2 / (β ^ 2 + t ^ 2)))) = Real.exp (a * β / (β ^ 2 + t ^ 2)) / Real.exp (a / β) := by
    rw [← Real.exp_sub]
    congr 1
    field_simp
    ring
  rw [x1, x2, x3]
  have := Real.exp_pos (a / β)
  field_simp

theorem nonneg (a β t : ℝ) : 0 ≤ common a β t := mul_nonneg (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (by positivity)) _) (Real.exp_pos _).le

/-- **Moments far apart have almost nothing in common.** -/
theorem fades {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) : Tendsto (common a β) atTop (𝓝 0) := by
  have l1 : Tendsto (fun t : ℝ => β ^ 2 + t ^ 2) atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have l2 : Tendsto (fun t : ℝ => β ^ 2 / (β ^ 2 + t ^ 2)) atTop (𝓝 0) := l1.const_div_atTop _
  have l3 : Tendsto (fun t : ℝ => (β ^ 2 / (β ^ 2 + t ^ 2)) ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    have := l2.rpow_const (p := (3 / 4 : ℝ)) (Or.inr (by norm_num))
    rwa [Real.zero_rpow (by norm_num)] at this
  refine squeeze_zero (nonneg a β) (fun t => ?_) l3
  refine mul_le_of_le_one_right (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (by positivity)) _) (Real.exp_le_one_iff.mpr ?_)
  rw [neg_nonpos]
  positivity

/-- **As many moments as one likes.** For every number `K` and every bound `δ` there are `K` times such that any two moments have less than `δ` in common. -/
theorem unlimited {a β : ℝ} (ha : 0 ≤ a) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) : ∃ t : Fin K → ℝ, ∀ i j, i < j → common a β (t j - t i) < δ := by
  obtain ⟨T, hT⟩ := (eventually_atTop.mp ((fades ha hβ).eventually (gt_mem_nhds hδ)))
  refine ⟨fun i => i * max T 1, fun i j hij => hT _ ?_⟩
  have h : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℕ) + 1 ≤ j := hij
    have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have m : 0 ≤ max T 1 := le_max_of_le_right zero_le_one
  calc T ≤ 1 * max T 1 := by rw [one_mul]; exact le_max_left _ _
    _ ≤ ((j : ℝ) - i) * max T 1 := by gcongr
    _ = _ := by ring

#print axioms is_common
#print axioms nonneg
#print axioms fades
#print axioms unlimited
end Disk
