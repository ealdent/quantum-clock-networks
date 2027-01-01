import ModularTime.AreaOrbitPartial

/-! Integrated error for a bounded score for arbitrary amplitudes,
phases and distinct positive frequencies, including all resonances. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset MeasureTheory Filter Topology
set_option maxHeartbeats 1320000
variable {s : Finset ℕ}

theorem arctan_sum (hs : ∀ j ∈ s, 0 < j) (A θ : ℕ → ℝ) :
    (∫ t in (0:ℝ)..π, ‖∑ j ∈ s, arctan (A j*sin (2*j*t+θ j))‖^2) ≤
      π^2/6 * (π/2 * ∑ j ∈ s, allowance (A j)) := by
  let F := fun (n : ℕ) (t : ℝ) => ‖∑ j ∈ s, part n (A j) (2*j*t+θ j)‖^2
  let f := fun t : ℝ => ‖∑ j ∈ s, arctan (A j*sin (2*j*t+θ j))‖^2
  let C := (∑ j ∈ s, √(π^2/6 * allowance (A j)))^2
  have hC (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ C := by
    unfold F C
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
      (sum_le_sum fun j _ => part_bound n _ _)) 2
  have hc (n : ℕ) : Continuous (F n) := by
    unfold F part
    fun_prop
  have ht (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (f t)) :=
    (tendsto_finset_sum s (fun j _ => visible (A j) (2*j*t+θ j))).norm.pow 2
  have hlim : Tendsto (fun n => ∫ t in Set.Ioc (0:ℝ) π, F n t)
      atTop (𝓝 (∫ t in Set.Ioc (0:ℝ) π, f t)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hc n).aestronglyMeasurable)
      (integrableOn_const (by exact measure_Ioc_lt_top.ne))
      (fun n => Eventually.of_forall (hC n)) (Eventually.of_forall ht)
  rw [intervalIntegral.integral_of_le pi_pos.le]
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  unfold F
  simp_rw [part_as_signal]
  exact multi_order hs (orders_pos n) _ _ (fun j _ => score_energy (A j) _ (orders_pos n))

theorem orbit_price {A r b a : ℝ} (hb : 1 ≤ b) (ha : 1 ≤ a) (he : a^2 = 1+r^2)
    (h : A = b*r) : allowance A ≤ 2*(b*a-1) := by
  have hp : 0 < b := by linarith
  have hq : 0 < a := by linarith
  have hs : √(1+A^2) ≤ b*a := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [h,mul_pow,mul_pow,he]
    nlinarith only [hb]
  unfold allowance
  linarith

end ModularTime.Gowdy.Typical
