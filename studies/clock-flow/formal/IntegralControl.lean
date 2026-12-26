import ClockFlow.OneInterval

/-! Uniform control of tests with bounded derivative. The centering
parameter stays in a compact interval, independently of the measure. -/
noncomputable section
namespace ClockFlow.Interval
open Real MeasureTheory
variable {s a b x r : ℝ}

theorem primitive_small (k : Field) (hk : ∀ y ∈ Set.Icc (0:ℝ) 1, |k y| ≤ 1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) : |primitive k x| ≤ 1 := by
  have e : ∀ y ∈ Set.uIoc (0:ℝ) x, ‖k y‖ ≤ 1 := by
    rw [Set.uIoc_of_le hx.1]
    exact fun y hy => hk _ ⟨hy.1.le,hy.2.trans hx.2⟩
  have t := intervalIntegral.norm_integral_le_of_norm_le_const e
  rw [one_mul,sub_zero,abs_of_nonneg hx.1] at t
  exact t.trans hx.2

theorem shape_bounds (hs : 0 < s) (q : r ∈ Set.Icc (-1:ℝ) 0) (e : x ∈ Set.Icc (0:ℝ) 1) :
    |mode s r x| ≤ cosh s ∧ |partner s r x| ≤ cosh s := by
  have k : cosh (s*x) ≤ cosh s := by
    rw [cosh_le_cosh,abs_of_nonneg (mul_nonneg hs.le e.1),abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le e.2
  have l := sinh_lt_cosh (s*x)
  have m := sinh_nonneg_iff.mpr (mul_nonneg hs.le e.1)
  have z := cosh_pos (s*x)
  simp only [mode,partner,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    sh,ch,ContinuousMap.coe_mk,abs_le]
  constructor <;> constructor <;> nlinarith [q.1,q.2]

namespace Reading
variable (L : Reading a b)

theorem center_range (hs : 0 < s) : L.center s ∈ Set.Icc (-1:ℝ) 0 := by
  have u := L.positive (sh s) (fun x hx => sinh_nonneg_iff.mpr (mul_nonneg hs.le hx.1))
  have v := L.positive (ch s - sh s) (fun x _ => sub_nonneg.mpr (sinh_lt_cosh (s*x)).le)
  rw [map_sub] at v
  rw [center,Set.mem_Icc,le_div_iff₀ (L.ch_pos s),div_le_iff₀ (L.ch_pos s)]
  constructor <;> linarith

theorem variance (f : Field) : 0 ≤ L.mean (f*f)-(L.mean f)^2 := by
  let c := L.mean f
  have e := L.positive ((f-c • 1)*(f-c • 1)) fun x _ =>
    mul_self_nonneg ((f-c • (1:Field)) x)
  have k : (f-c • 1)*(f-c • 1) = f*f-(2*c) • f + (c^2) • (1:Field) := by
    ext x
    simp
    ring
  rw [k,map_add,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,L.mean_one] at e
  unfold c at e
  linarith

theorem ceiling (s : ℝ) (f g : Field) {d : ℝ}
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1, |g y| ≤ d) : L.form s f g ≤ d^2 := by
  have z := L.pos ((d^2) • 1 - g*g) (fun x hx => by
    have t := pow_le_pow_left₀ (abs_nonneg _) (h _ hx) 2
    rw [sq_abs] at t
    simpa [sq] using sub_nonneg.mpr t)
  rw [map_sub,map_smul,smul_eq_mul,L.mass] at z
  unfold form
  linarith [mul_nonneg (sq_nonneg s) (L.variance f),
    mul_nonneg (sq_nonneg d) (add_pos L.left L.right).le]

end Reading
end ClockFlow.Interval
