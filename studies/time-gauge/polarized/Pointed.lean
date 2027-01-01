import Minors

/- **The least value at a point.** A function that is analytic in the disc has an average square on the circle. If the value at a point inside of the disc is given, this average has a least value. This file proves the bound, and that polynomials come as near to it as one likes, also with a weight. -/
namespace Pointed
open MeasureTheory Filter Topology Least Minors
open scoped ComplexConjugate Real

variable {α : ℂ} (hα : ‖α‖ < 1)
include hα

/-- The function that gives the value at `α` as an average. -/
noncomputable def probe (α : ℂ) (z : ℂ) : ℂ := (1 - conj α * z)⁻¹

omit hα in
theorem probe_ne {R : ℝ} (hR : ‖α‖ * R < 1) {z : ℂ} (hz : ‖z‖ ≤ R) : 1 - conj α * z ≠ 0 := fun h => by
  have e : conj α * z = 1 := (sub_eq_zero.mp h).symm
  have n := congrArg norm e
  rw [norm_mul, norm_one, RCLike.norm_conj] at n
  have := mul_le_mul_of_nonneg_left hz (norm_nonneg α)
  linarith

theorem probe_good : Good (probe α) := by
  refine DiffContOnCl.inv ?_ fun z hz => ?_
  · exact ((differentiable_const _).sub ((differentiable_const _).mul differentiable_id)).diffContOnCl
  · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hz
    exact probe_ne (R := 1) (by rwa [mul_one]) hz

/-- **The value at a point as an average.** -/
theorem reproduce {g : ℂ → ℂ} (hg : Good g) : ∫ θ, conj (probe α (rim θ)) * g (rim θ) ∂around = g α := by
  have c := hg.circleIntegral_sub_inv_smul (w := α) (by rwa [mem_ball_zero_iff])
  rw [circleIntegral] at c
  have e : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) 1) θ • ((circleMap (0 : ℂ) 1 θ - α)⁻¹ • g (circleMap 0 1 θ)) = Complex.I * (conj (probe α (rim θ)) * g (rim θ)) := fun θ => by
    have u := rim_conj θ
    have n : rim θ - α ≠ 0 := fun h => by
      have := congrArg norm (sub_eq_zero.mp h)
      rw [rim, norm_circleMap_zero, abs_one] at this
      exact absurd this.symm (ne_of_lt hα)
    have p : conj (probe α (rim θ)) = rim θ * (rim θ - α)⁻¹ := by
      rw [probe, map_inv₀, map_sub, map_mul, map_one, Complex.conj_conj]
      have k : 1 - α * conj (rim θ) = conj (rim θ) * (rim θ - α) := by linear_combination -u
      have c0 : conj (rim θ) ≠ 0 := right_ne_zero_of_mul (by rw [u]; exact one_ne_zero)
      rw [k, mul_inv]
      congr 1
      exact inv_eq_of_mul_eq_one_left u
    rw [p, deriv_circleMap, smul_eq_mul, smul_eq_mul]
    show rim θ * Complex.I * ((rim θ - α)⁻¹ * g (rim θ)) = _
    ring
  simp only [e] at c
  rw [intervalIntegral.integral_const_mul, smul_eq_mul] at c
  have c' : ∫ θ in (0 : ℝ)..2 * π, conj (probe α (rim θ)) * g (rim θ) = 2 * π * g α := mul_left_cancel₀ Complex.I_ne_zero (c.trans (by ring))
  rw [around_integral, c']
  push_cast
  field_simp

theorem gap_pos : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]

omit hα in
theorem probe_self : probe α α = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)⁻¹ := by
  rw [probe, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

omit hα in
theorem square_average (g : ℂ → ℂ) : ((∫ θ, ‖g (rim θ)‖ ^ 2 ∂around : ℝ) : ℂ) = ∫ θ, conj (g (rim θ)) * g (rim θ) ∂around := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **The average square of the best function.** -/
theorem probe_square : ∫ θ, ‖probe α (rim θ)‖ ^ 2 ∂around = (1 - ‖α‖ ^ 2)⁻¹ := by
  have s := square_average (probe α)
  rw [reproduce hα (probe_good hα), probe_self] at s
  exact_mod_cast s

/-- **The bound.** The average square is at least `(1 - |α|²) |g α|²`. -/
theorem point_bound {g : ℂ → ℂ} (hg : Good g) : (1 - ‖α‖ ^ 2) * ‖g α‖ ^ 2 ≤ ∫ θ, ‖g (rim θ)‖ ^ 2 ∂around := by
  let t : ℂ := g α * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)
  have cg := hg.continuous
  have cp := (probe_good hα).continuous
  have g0 := gap_pos hα
  have nn : 0 ≤ ∫ θ, ‖g (rim θ) - t * probe α (rim θ)‖ ^ 2 ∂around := integral_nonneg fun θ => by positivity
  have e : ∀ θ, ‖g (rim θ) - t * probe α (rim θ)‖ ^ 2 = ‖g (rim θ)‖ ^ 2 + ‖t‖ ^ 2 * ‖probe α (rim θ)‖ ^ 2 - 2 * (conj t * (conj (probe α (rim θ)) * g (rim θ))).re := fun θ => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, map_mul]
    congr 3
    ring
  have i1 : Integrable (fun θ => ‖g (rim θ)‖ ^ 2) around := averaged (cg.norm.pow 2)
  have i2 : Integrable (fun θ => ‖t‖ ^ 2 * ‖probe α (rim θ)‖ ^ 2) around := averaged (continuous_const.mul (cp.norm.pow 2))
  have i3 : Integrable (fun θ => conj t * (conj (probe α (rim θ)) * g (rim θ))) around := averaged (continuous_const.mul ((Complex.continuous_conj.comp cp).mul cg))
  have i12 : Integrable (fun θ => ‖g (rim θ)‖ ^ 2 + ‖t‖ ^ 2 * ‖probe α (rim θ)‖ ^ 2) around := i1.add i2
  have i3' : Integrable (fun θ => 2 * (conj t * (conj (probe α (rim θ)) * g (rim θ))).re) around := i3.re.const_mul 2
  have re := integral_re i3
  simp only [RCLike.re_to_complex] at re
  simp only [e] at nn
  rw [integral_sub i12 i3', integral_add i1 i2, integral_const_mul, integral_const_mul, probe_square hα] at nn
  rw [re, integral_const_mul, reproduce hα hg] at nn
  have k1 : (conj t * g α).re = (1 - ‖α‖ ^ 2) * ‖g α‖ ^ 2 := by
    have : conj t * g α = (((1 - ‖α‖ ^ 2) * ‖g α‖ ^ 2 : ℝ) : ℂ) := by
      simp only [t]
      rw [map_mul, Complex.conj_ofReal, mul_right_comm, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  have k2 : ‖t‖ ^ 2 * (1 - ‖α‖ ^ 2)⁻¹ = (1 - ‖α‖ ^ 2) * ‖g α‖ ^ 2 := by
    simp only [t]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg g0.le]
    field_simp
  rw [k1, k2] at nn
  linarith

/-- Functions that are analytic in a disc larger than the unit disc. -/
def Wide (F : ℂ → ℂ) : Prop := ∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ F (Metric.ball 0 R)

omit hα in
theorem Wide.good {F : ℂ → ℂ} (h : Wide F) : Good F := by
  obtain ⟨R, hR, d⟩ := h
  refine DifferentiableOn.diffContOnCl (d.mono ?_)
  rw [closure_ball _ one_ne_zero]
  exact Metric.closedBall_subset_ball hR

omit hα in
theorem Wide.mul {F G : ℂ → ℂ} (h : Wide F) (h' : Wide G) : Wide fun z => F z * G z := by
  obtain ⟨R, hR, d⟩ := h
  obtain ⟨R', hR', d'⟩ := h'
  exact ⟨min R R', lt_min hR hR', (d.mono (Metric.ball_subset_ball (min_le_left _ _))).mul (d'.mono (Metric.ball_subset_ball (min_le_right _ _)))⟩

omit hα in
theorem Wide.const (c : ℂ) : Wide fun _ => c := ⟨2, one_lt_two, differentiableOn_const c⟩

omit hα in
/-- **Polynomials come near to every such function**, evenly in the whole unit disc. -/
theorem near_poly {F : ℂ → ℂ} (hF : Wide F) {ε : ℝ} (ε0 : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ d : Fin n → ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z - poly d z‖ ≤ ε := by
  obtain ⟨R, hR, dF⟩ := hF
  let R₁ : NNReal := ⟨(1 + R) / 2, by linarith⟩
  let R₂ : NNReal := ⟨(3 + R) / 4, by linarith⟩
  have h1 : (R₁ : ℝ) < R := by show (1 + R) / 2 < R; linarith
  have h2 : (R₂ : ℝ) < R₁ := by show (3 + R) / 4 < (1 + R) / 2; linarith
  have h3 : 1 < (R₂ : ℝ) := by show 1 < (3 + R) / 4; linarith
  have R0 : 0 < R₁ := by rw [← NNReal.coe_pos]; linarith
  have s := (dF.mono (Metric.closedBall_subset_ball h1)).hasFPowerSeriesOnBall R0
  have u := s.tendstoUniformlyOn (r' := R₂) (by exact_mod_cast h2)
  rw [Metric.tendstoUniformlyOn_iff] at u
  obtain ⟨N, hN⟩ := eventually_atTop.mp (u ε ε0)
  refine ⟨N, fun n hn => ⟨fun k => (cauchyPowerSeries F 0 R₁).coeff k, fun z hz => ?_⟩⟩
  have := hN n hn z (by rw [mem_ball_zero_iff]; linarith)
  rw [zero_add, dist_eq_norm] at this
  refine le_of_eq_of_le ?_ this.le
  congr 2
  rw [FormalMultilinearSeries.partialSum, Finset.sum_range, poly]
  exact Finset.sum_congr rfl fun k _ => by rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]

omit hα in
/-- A polynomial minus its value at `α` has the factor `z - α`. -/
theorem factor_poly (α : ℂ) : ∀ {n : ℕ} (d : Fin (n + 1) → ℂ), ∃ e : Fin n → ℂ, ∀ z, poly d z - poly d α = (z - α) * poly e z := fun {n} => by
  have head : ∀ {n : ℕ} (d : Fin (n + 1) → ℂ) (z : ℂ), poly d z = d 0 + z * poly (fun k => d k.succ) z := fun d z => by
    rw [poly, Fin.sum_univ_succ, poly, Finset.mul_sum, Fin.val_zero, pow_zero, mul_one]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [Fin.val_succ]
    ring
  induction n with
  | zero => exact fun d => ⟨Fin.elim0, fun z => by simp [poly]⟩
  | succ n ih =>
    intro d
    obtain ⟨e, he⟩ := ih fun k => d k.succ
    refine ⟨fun k => d k.succ + α * (Fin.snoc e 0 : Fin (n + 1) → ℂ) k, fun z => ?_⟩
    have pad : poly (Fin.snoc e 0 : Fin (n + 1) → ℂ) z = poly e z := by
      rw [poly, Fin.sum_univ_castSucc, Fin.snoc_last, zero_mul, add_zero, poly]
      exact Finset.sum_congr rfl fun k _ => by rw [Fin.snoc_castSucc, Fin.coe_castSucc]
    have sum : poly (fun k => d k.succ + α * (Fin.snoc e 0 : Fin (n + 1) → ℂ) k) z = poly (fun k => d k.succ) z + α * poly e z := by
      rw [← pad, poly, poly, poly, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [sum, head d z, head d α]
    linear_combination α * he z

omit hα in
theorem poly_one {n : ℕ} (d : Fin (n + 1) → ℂ) (c z : ℂ) : poly d z + c = poly (Function.update d 0 (d 0 + c)) z := by
  rw [poly, poly, Fin.sum_univ_succ, Fin.sum_univ_succ, Function.update_self]
  simp only [Function.update_of_ne (Fin.succ_ne_zero _), Fin.val_zero, pow_zero]
  ring

/-- The same with polynomials that are one at `α`. -/
theorem near_fixed {F : ℂ → ℂ} (hF : Wide F) (one : F α = 1) {ε : ℝ} (ε0 : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, ∃ e : Fin n → ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F z - fixed α e z‖ ≤ ε := by
  obtain ⟨N, hN⟩ := near_poly hF (half_pos ε0)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨d, hd⟩ := hN (n + 1) (by omega)
  obtain ⟨e, he⟩ := factor_poly α d
  refine ⟨e, fun z hz => ?_⟩
  have a := hd z hz
  have b := hd α hα.le
  have k : F z - fixed α e z = (F z - poly d z) - (F α - poly d α) := by
    rw [fixed, ← he z, one]
    ring
  rw [k]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **The bound is reached in the limit**, with a weight `|Y|²`. -/
theorem point_reached {Y : ℂ → ℂ} (hY : Wide Y) (hY' : Wide fun z => (Y z)⁻¹) (ne : ∀ z : ℂ, ‖z‖ ≤ 1 → Y z ≠ 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ e : Fin n → ℂ, ∫ θ, ‖fixed α e (rim θ) * Y (rim θ)‖ ^ 2 ∂around ≤ (1 - ‖α‖ ^ 2) * ‖Y α‖ ^ 2 + ε := by
  have g0 := gap_pos hα
  have a0 := norm_nonneg α
  have wp : Wide (probe α) := by
    refine ⟨2 / (1 + ‖α‖), by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
    refine DifferentiableOn.inv ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)) fun z hz => ?_
    rw [mem_ball_zero_iff] at hz
    exact probe_ne (by rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith) hz.le
  let t : ℂ := Y α * ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)
  let F : ℂ → ℂ := fun z => t * probe α z * (Y z)⁻¹
  have hF : Wide F := ((Wide.const t).mul wp).mul hY'
  have one : F α = 1 := by
    have y0 := ne α hα.le
    have g1 : ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast g0.ne'
    simp only [F, t]
    rw [probe_self]
    field_simp
  have FY : ∀ θ, F (rim θ) * Y (rim θ) = t * probe α (rim θ) := fun θ => by
    have y0 := ne (rim θ) (by simpa using rim_mem θ)
    simp only [F]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B, ∀ θ, ‖Y (rim θ)‖ ≤ B := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hY.good.continuousOn_ball
    exact ⟨C, fun θ => hC _ (rim_mem θ)⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ θ, ‖t * probe α (rim θ)‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn ((Wide.const t).mul wp).good.continuousOn_ball
    exact ⟨C, fun θ => hC _ (rim_mem θ)⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let δ := min 1 (ε / ((B + 1) * (2 * C + B + 1)))
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨N, hN⟩ := near_fixed hα hF one δ0
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨e, he⟩ := hN n hn
  refine ⟨e, ?_⟩
  have pt : ∀ θ, ‖fixed α e (rim θ) * Y (rim θ)‖ ^ 2 ≤ ‖t * probe α (rim θ)‖ ^ 2 + ε := fun θ => by
    have z1 : ‖rim θ‖ ≤ 1 := by simpa using rim_mem θ
    have d : ‖fixed α e (rim θ) * Y (rim θ) - t * probe α (rim θ)‖ ≤ δ * B := by
      rw [← FY, ← sub_mul, norm_mul]
      refine mul_le_mul ?_ (hB θ) (norm_nonneg _) δ0.le
      rw [norm_sub_rev]
      exact he _ z1
    have up : ‖fixed α e (rim θ) * Y (rim θ)‖ ≤ ‖t * probe α (rim θ)‖ + δ * B := by
      have := norm_add_le (fixed α e (rim θ) * Y (rim θ) - t * probe α (rim θ)) (t * probe α (rim θ))
      rw [sub_add_cancel] at this
      linarith
    have sq := pow_le_pow_left₀ (norm_nonneg _) up 2
    have small : δ * ((B + 1) * (2 * C + B + 1)) ≤ ε := by
      have := min_le_right 1 (ε / ((B + 1) * (2 * C + B + 1)))
      rwa [le_div_iff₀ (by positivity)] at this
    have δ1 : δ ≤ 1 := min_le_left _ _
    have c := hC θ
    have n0 := norm_nonneg (t * probe α (rim θ))
    have dB : 0 ≤ δ * B := by positivity
    have k1 : 2 * ‖t * probe α (rim θ)‖ * (δ * B) ≤ 2 * C * (δ * B) := mul_le_mul_of_nonneg_right (by linarith) dB
    have k2 : (δ * B) * (δ * B) ≤ B * (δ * B) := mul_le_mul_of_nonneg_right (by nlinarith) dB
    have k3 : 2 * C * (δ * B) + B * (δ * B) ≤ δ * ((B + 1) * (2 * C + B + 1)) := by
      have : 0 ≤ δ * (2 * C + 2 * B + 1) := by positivity
      nlinarith
    nlinarith
  have i1 : Integrable (fun θ => ‖fixed α e (rim θ) * Y (rim θ)‖ ^ 2) around := averaged (((fixed_mild α e).mul hY.good.continuous).norm.pow 2)
  have i2 : Integrable (fun θ => ‖t * probe α (rim θ)‖ ^ 2) around := averaged ((continuous_const.mul wp.good.continuous).norm.pow 2)
  refine (integral_mono i1 (i2.add (integrable_const ε)) pt).trans (le_of_eq ?_)
  have v : ∫ θ, ‖t * probe α (rim θ)‖ ^ 2 ∂around = (1 - ‖α‖ ^ 2) * ‖Y α‖ ^ 2 := by
    simp only [norm_mul, mul_pow]
    rw [integral_const_mul, probe_square hα]
    simp only [t]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg g0.le]
    field_simp
  show ∫ θ, (‖t * probe α (rim θ)‖ ^ 2 + ε) ∂around = _
  rw [integral_add i2 (integrable_const ε), v, integral_const]
  simp

#print axioms probe_ne
#print axioms probe_good
#print axioms reproduce
#print axioms gap_pos
#print axioms probe_self
#print axioms square_average
#print axioms probe_square
#print axioms point_bound
#print axioms Wide.good
#print axioms Wide.mul
#print axioms Wide.const
#print axioms near_poly
#print axioms factor_poly
#print axioms poly_one
#print axioms near_fixed
#print axioms point_reached
end Pointed
