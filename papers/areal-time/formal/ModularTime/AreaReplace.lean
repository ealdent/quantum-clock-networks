import ModularTime.AreaCharge
import ModularTime.AreaRisk

/-! A replacement estimate for the absolute value of the centered
generator sum. The local quadratic form bounds and the initial
reference variance enter as hypotheses. No state variance is used. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Finset Real
open scoped InnerProductSpace
set_option maxHeartbeats 700000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- v is the excited component of a purification. z is the image of
its ground component under the absolute-value difference operator.
a and b are expectations in the excited block before and after reset. -/
theorem replace {v z : H} {a b e t : ℝ} (ht : 0 ≤ t) (hv : ‖v‖^2 ≤ e/2)
    (hz : ‖z‖ ≤ t) (ha : |a| ≤ t*(e/2+‖v‖^2)) (hb : |b| ≤ t*‖v‖^2) :
    |2*⟪v,z⟫_ℝ + a - b| ≤ 2*t*(√e+e) := by
  have he : 0 ≤ e := by linarith only [hv,sq_nonneg ‖v‖]
  have hg : |⟪v,z⟫_ℝ| ≤ √e*t :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (Real.le_sqrt_of_sq_le (by linarith only [hv,he])) hz
        (norm_nonneg _) (Real.sqrt_nonneg e))
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hg,ha,hb,mul_le_mul_of_nonneg_left hv ht,mul_nonneg ht he]

/-- Replace one marginal at a time. F k is the expected absolute
error after restoring the first k reference factors. -/
theorem telescope {N : ℕ} {F α e : ℕ → ℝ} {C : ℝ}
    (hinit : F N ≤ C*√(∑ i ∈ range N, α i^2))
    (hstep : ∀ i < N, |F i - F (i+1)| ≤ 2*(C*|α i|)*(√(e i)+e i)) :
    F 0 ≤ C*√(∑ i ∈ range N, α i^2) +
      2*C * ∑ i ∈ range N, |α i| * (√(e i)+e i) := by
  have h := sum_le_sum (s:=range N) (fun i hi =>
    (le_abs_self _).trans (hstep i (mem_range.mp hi)))
  rw [sum_range_sub',show (∑ i ∈ range N, 2*(C*|α i|)*(√(e i)+e i)) =
      2*C * ∑ i ∈ range N, |α i| * (√(e i)+e i) by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring] at h
  linarith only [h,hinit]

variable {ι : Type*} [Fintype ι] {m T E E₀ : ℝ} {n d h u b e : ι → ℝ}

/-- The averaged absolute bias of all blocks is controlled by the
same dual term which pays for the adversarial preparation. -/
theorem budget (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i)
    (hn : n ∈ feasible m T) (hu : ∀ i, 0 ≤ u i)
    (hb : ∀ i, 0 < b i) (hE : ∀ i, b i*d i = E)
    (he : ∀ i, e i ∈ Set.Icc 0 E₀) (hs : ∑ i, b i*e i ≤ E) :
    (∑ i, w h d u n i * (√(e i)+e i)) ≤
      (1+√E₀) * √(signal h d u n) := by
  have hw (i : ι) : 0 ≤ w h d u n i :=
    mul_nonneg (hn.1.1 i) (div_nonneg (hu i)
      (add_nonneg (hh i).le (mul_nonneg (hd i) (hn.1.1 i))))
  have hi : penalty h d u n ≤ signal h d u n :=
    (le_add_of_nonneg_right (sum_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (hn.1.1 i) (hh i).le) (sq_nonneg _)))).trans_eq (identity hh hd hn u)
  have hx : (∑ i, w h d u n i * √(e i))^2 ≤ penalty h d u n := by
    apply le_trans (weighted_Cauchy _ _ hb)
    simp_rw [Real.sq_sqrt (he _).1]
    apply le_trans (mul_le_mul_of_nonneg_left hs (sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (hb i).le))
    rw [sum_mul,penalty]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [← hE i]
    have := hb i
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le (hx.trans hi)) (by positivity : 0 ≤ 1 + √E₀))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hl := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (he i).2) (Real.sqrt_nonneg (e i))
  rw [Real.mul_self_sqrt (he i).1] at hl
  linarith only [mul_le_mul_of_nonneg_left hl (hw i)]

end ModularTime.Gowdy.Design.Charge
