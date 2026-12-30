import ModularTime.TwoSided

noncomputable section
namespace ModularTime.SpectrumTest
open MeasureTheory Set Real Filter
open scoped Topology InnerProductSpace


theorem one_bound {p x y : ℝ} (u : 0 ≤ p) (v : 0 ≤ y)
    (q : x ≤ p*(1-p)) (a : x^2 ≤ p*y) : x-y ≤ 4/27 := by
  rcases u.eq_or_lt with r|r
  · nlinarith
  apply le_of_mul_le_mul_left _ r
  rcases le_total p (1/2) with w|w
  · nlinarith [sq_nonneg (x-p/2),mul_le_mul_of_nonneg_left w u]
  have k : 0 ≤ (p*(1-p)-x)*(p-p*(1-p)-x) :=
    mul_nonneg (sub_nonneg.mpr q) (by
      nlinarith [mul_le_mul_of_nonneg_left w u])
  have z := mul_nonneg (sq_nonneg (p-2/3)) (show 0 ≤ p+1/3 by linarith)
  nlinarith [mul_nonneg u z]

theorem mean_vanish {e : ℝ → ℝ} (hc : Continuous e) (hn : ∀ t, 0 ≤ e t)
    (v : avg e = 0) : ∀ t ∈ Icc (0:ℝ) 1, e t = 0 := by
  have n : 0 ≤ᶠ[ae draw] (fun t => weight t * e t) := by
    filter_upwards [weight_nonneg] with t ht
    exact mul_nonneg ht (hn t)
  have a := (integral_eq_zero_iff_of_nonneg_ae n (w_int hc)).mp v
  have eq : EqOn (fun t => weight t * e t) 0 (Ioc (0:ℝ) 1) := by
    apply Measure.eqOn_of_ae_eq (μ := volume) a
    · exact (show Continuous (fun t => weight t * e t) by unfold weight; fun_prop).continuousOn
    · exact continuous_const.continuousOn
    rw [interior_Ioc,closure_Ioo zero_ne_one]
    exact Ioc_subset_Icc_self
  have d : EqOn e 0 (Ioo (0:ℝ) 1) := by
    intro t ht
    have k : weight t * e t = 0 := eq (Ioo_subset_Ioc_self ht)
    exact (mul_eq_zero.mp k).resolve_left (ne_of_gt (by unfold weight; linarith [ht.2]))
  have p := d.closure hc continuous_const
  rwa [closure_Ioo zero_ne_one] at p

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {p : ℝ} {d e : ℝ → ℝ}

/-- A gap uniform in the size of the device, and in its bandwidth. -/
theorem Data.extreme_energy (h : Data μ p d e) (a : positive μ = 0 ∨ negative μ = 0) :
    score d e ≤ 4/27 :=
  one_bound h.prob (div_nonneg (avg_nonneg h.pos) (sq_nonneg _)) h.upper.2.1 (h.gap a)

theorem Data.ceiling (h : Data μ p d e) : score d e ≤ 1/4 :=
  h.upper.1.trans (h.upper.2.1.trans h.upper.2.2)

theorem Data.exact (h : Data μ p d e) (s : score d e = 1/4) :
    p = 1/2 ∧ (∀ᵐ x ∂μ, |x| = π) ∧ positive μ = 1/8 ∧ negative μ = 1/8 ∧
    ∀ t ∈ Icc (0:ℝ) 1, e t = 0 := by
  obtain ⟨u,v,w⟩ := h.upper
  have m : mismatches d = 1/4 := by linarith
  have j : p = 1/2 := by nlinarith [sq_nonneg (p-1/2)]
  have r : avg e = 0 := by
    unfold score at s
    have k : avg e / top^2 = 0 := by linarith
    exact (div_eq_zero_iff.mp k).resolve_right (pow_ne_zero _ top_pos.ne')
  have a := h.both
  rw [m,r,mul_zero,sqrt_zero,zero_div] at a
  have b := le_min_iff.mp ((le_max_right _ _).trans a)
  have t := h.mass
  rw [j] at t
  have k := side_sum μ
  refine ⟨j,capture_exact.mp ?_,?_,?_,mean_vanish h.cont h.pos r⟩
  · rw [← h.read,m,t]
    norm_num
  all_goals linarith


end ModularTime.SpectrumTest

