import Mathlib.MeasureTheory.Function.L2Space
import Leftover
import Halved

/- **Determinants with two rows of functions.** The averages of a metric with both polarizations form a matrix with two blocks. This file treats the case that the blocks differ from a single weight `|h|²` by a factor with two simple poles `b` and `1/b`. The determinant is then the product of two determinants with one weight each and of a determinant with only two rows. The last one has a limit for many rows, and this file finds it. -/
namespace Twofold
open MeasureTheory Filter Topology Least Minors Pointed Szego Rising Leftover
open Matrix (fromBlocks)
open scoped ComplexConjugate Real InnerProductSpace

/-- The functions on the circle whose square has an average. -/
noncomputable abbrev Circle := Lp ℂ 2 around

theorem mild_mem {f : ℂ → ℂ} (hf : Mild f) : MemLp (fun θ => f (rim θ)) 2 around := (memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable hf)).mpr (averaged ((Continuous.norm hf).pow 2))

/-- A function as an element of this space. -/
noncomputable def on (f : ℂ → ℂ) (hf : Mild f) : Circle := (mild_mem hf).toLp _

variable {f g : ℂ → ℂ} (hf : Mild f) (hg : Mild g)

theorem on_inner : ⟪on f hf, on g hg⟫_ℂ = ∫ θ, conj (f (rim θ)) * g (rim θ) ∂around := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(mild_mem hf).coeFn_toLp, (mild_mem hg).coeFn_toLp] with θ h1 h2
  rw [on, on, h1, h2, RCLike.inner_apply, mul_comm]

theorem on_same (h : ∀ θ, f (rim θ) = g (rim θ)) : on f hf = on g hg := (MemLp.toLp_eq_toLp_iff _ _).mpr (Eventually.of_forall h)

theorem on_norm : ‖on f hf‖ ^ 2 = ∫ θ, ‖f (rim θ)‖ ^ 2 ∂around := by
  have h := on_inner hf hf
  rw [inner_self_eq_norm_sq_to_K, ← square_average f] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  exact h

theorem on_small {C : ℝ} (C0 : 0 ≤ C) (h : ∀ θ, ‖f (rim θ)‖ ≤ C) : ‖on f hf‖ ≤ C := by
  refine le_of_sq_le_sq ?_ C0
  rw [on_norm]
  refine (integral_mono (averaged ((Continuous.norm hf).pow 2)) (integrable_const (C ^ 2)) fun θ => pow_le_pow_left₀ (norm_nonneg _) (h θ) 2).trans ?_
  simp

theorem on_sub : on f hf - on g hg = on (fun z => f z - g z) (Continuous.sub hf hg) := (MemLp.toLp_sub _ _).symm

theorem on_smul (c : ℂ) : c • on f hf = on (fun z => c * f z) ((Mild.const c).mul hf) := (MemLp.toLp_const_smul _ _).symm

theorem on_add : on f hf + on g hg = on (fun z => f z + g z) (hf.add hg) := (MemLp.toLp_add _ _).symm

theorem on_zero : on (fun _ => 0) (Mild.const 0) = 0 := by
  rw [← norm_eq_zero]
  exact le_antisymm (on_small _ le_rfl fun θ => norm_zero.le) (norm_nonneg _)

theorem on_sum {κ : Type*} (s : Finset κ) {f : κ → ℂ → ℂ} (hf : ∀ k, Mild (f k)) : ∑ k ∈ s, on (f k) (hf k) = on (fun z => ∑ k ∈ s, f k z) (continuous_finset_sum s fun k _ => hf k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using on_zero.symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, on_add]
    exact on_same _ _ fun θ => by rw [Finset.sum_insert hi]

section weight
variable {β : ℕ → ℂ} (fβ : Fast β)
include fβ

theorem lift_mild : Mild (lift β) := fβ.lift.good.continuous

omit fβ in
theorem lift_neg (β : ℕ → ℂ) (z : ℂ) : lift (-β) z = (lift β z)⁻¹ := by
  rw [lift, lift, ← Complex.exp_neg, ser, ser, ← tsum_neg]
  exact congrArg _ (tsum_congr fun k => neg_mul _ _)

omit fβ in
theorem lift_ne (β : ℕ → ℂ) (z : ℂ) : lift β z ≠ 0 := Complex.exp_ne_zero _

/-- The powers of `z`, multiplied by the function `h`. -/
noncomputable def rows (n : ℕ) (j : Fin (n + 1)) : Circle := on (fun z => z ^ (j : ℕ) * lift β z) ((Mild.pow _).mul (lift_mild fβ))

theorem rows_table (n : ℕ) : gram (rows fβ n) (rows fβ n) = table (load β) (n + 1) := by
  ext j k
  show ⟪rows fβ n j, rows fβ n k⟫_ℂ = meet _ _ _
  rw [rows, rows, on_inner, meet]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  show conj (rim θ ^ (j : ℕ) * lift β (rim θ)) * (rim θ ^ (k : ℕ) * lift β (rim θ)) = conj (rim θ ^ (j : ℕ)) * rim θ ^ (k : ℕ) * ((‖lift β (rim θ)‖ ^ 2 : ℝ) : ℂ)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_mul]
  ring

theorem rows_unit (n : ℕ) : IsUnit (gram (rows fβ n) (rows fβ n)).det := by
  rw [rows_table, (climb fβ _).2]
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (size_pos fβ _).ne')

theorem rows_poly {n : ℕ} (c : Fin (n + 1) → ℂ) : ∑ j, c j • rows fβ n j = on (fun z => poly c z * lift β z) ((poly_mild c).mul (lift_mild fβ)) := by
  simp only [rows, on_smul]
  rw [on_sum]
  refine on_same _ _ fun θ => ?_
  rw [poly, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A combination in the reversed order. -/
theorem rows_back {n : ℕ} (c : Fin (n + 1) → ℂ) (m : Mild fun z => z ^ n * poly c (conj z) * lift β z) : ∃ d : Fin (n + 1) → ℂ, ∑ j, d j • rows fβ n j = on (fun z => z ^ n * poly c (conj z) * lift β z) m := by
  refine ⟨fun j => c (Fin.rev j), ?_⟩
  rw [rows_poly]
  refine on_same _ _ fun θ => ?_
  congr 1
  rw [poly, poly, Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  have u := rim_conj θ
  have e : rim θ ^ n = rim θ ^ (n + 1 - (k + 1)) * rim θ ^ (k : ℕ) := by
    rw [← pow_add]
    congr 1
    have := k.2
    omega
  have o : rim θ ^ (k : ℕ) * conj (rim θ) ^ (k : ℕ) = 1 := by rw [← mul_pow, u, one_pow]
  rw [e]
  linear_combination -(c k * rim θ ^ (n + 1 - (k + 1))) * o

theorem lift_bound : ∃ B : ℝ, 0 < B ∧ ∀ θ, ‖lift β (rim θ)‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn fβ.lift.good.continuousOn_ball
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun θ => (hC _ (rim_mem θ)).trans (le_max_left _ _)⟩

omit fβ in
theorem rim_norm (θ : ℝ) : ‖rim θ‖ = 1 := by rw [rim, norm_circleMap_zero, abs_one]

/-- **For an analytic function the rest gets small.** -/
theorem rest_wide {F : ℂ → ℂ} (hF : Wide F) (m : Mild fun z => F z * lift β z) : Tendsto (fun n => rest (rows fβ n) (on _ m)) atTop (𝓝 0) := by
  obtain ⟨B, B0, hB⟩ := lift_bound fβ
  refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
  obtain ⟨N, hN⟩ := near_poly hF (ε := ε / (2 * B)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN (n + 1) (by omega)
  rw [dist_zero_right]
  refine (rest_least (rows_unit fβ n) _ c).trans_lt ?_
  rw [rows_poly, on_sub]
  refine (on_small _ (C := ε / 2) (by positivity) fun θ => ?_).trans_lt (by linarith)
  rw [← sub_mul, norm_mul]
  calc _ ≤ ε / (2 * B) * B := mul_le_mul (hc _ (rim_norm θ).le) (hB θ) (norm_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp

/-- The same in the reversed order. -/
theorem rest_back {F : ℂ → ℂ} (hF : Wide F) (m : ∀ n : ℕ, Mild fun z => z ^ n * F (conj z) * lift β z) : Tendsto (fun n => rest (rows fβ n) (on _ (m n))) atTop (𝓝 0) := by
  obtain ⟨B, B0, hB⟩ := lift_bound fβ
  refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
  obtain ⟨N, hN⟩ := near_poly hF (ε := ε / (2 * B)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN (n + 1) (by omega)
  have mc : Mild fun z => z ^ n * poly c (conj z) * lift β z := by
    refine ((Mild.pow n).mul ?_).mul (lift_mild fβ)
    exact continuous_finset_sum _ fun k _ => continuous_const.mul ((Complex.continuous_conj.comp rim_continuous).pow _)
  obtain ⟨d, hd⟩ := rows_back fβ c mc
  rw [dist_zero_right]
  refine (rest_least (rows_unit fβ n) _ d).trans_lt ?_
  rw [hd, on_sub]
  refine (on_small _ (C := ε / 2) (by positivity) fun θ => ?_).trans_lt (by linarith)
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_pow, rim_norm, one_pow, one_mul]
  calc _ ≤ ε / (2 * B) * B := mul_le_mul (hc _ (by rw [RCLike.norm_conj]; exact (rim_norm θ).le)) (hB θ) (norm_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp
end weight

theorem rim_apart {b : ℂ} (hb : ‖b‖ < 1) (θ : ℝ) : rim θ - b ≠ 0 := fun h => by
  have := congrArg norm (sub_eq_zero.mp h)
  rw [rim_norm] at this
  exact absurd this.symm hb.ne

theorem probe_rim {b : ℂ} (hb : ‖b‖ < 1) (θ : ℝ) : 1 - conj b * rim θ ≠ 0 := probe_ne (R := 1) (by rwa [mul_one]) (rim_norm θ).le

/-- On the circle the pole at `b` is the conjugate of an analytic function. -/
theorem pole_conj {b : ℂ} (hb : ‖b‖ < 1) (θ : ℝ) : (rim θ - b)⁻¹ = conj (rim θ * probe b (rim θ)) := by
  have n := rim_apart hb θ
  have u := rim_conj θ
  have m := (map_ne_zero (starRingEnd ℂ)).mpr (probe_rim hb θ)
  rw [probe, map_mul, map_inv₀, ← div_eq_mul_inv, eq_div_iff m, map_sub, map_mul, map_one, Complex.conj_conj]
  field_simp
  linear_combination -u

theorem probe_wide {b : ℂ} (hb : ‖b‖ < 1) : Wide (probe b) := by
  have b0 := norm_nonneg b
  refine ⟨2 / (1 + ‖b‖), by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
  refine DifferentiableOn.inv ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)) fun z hz => ?_
  rw [mem_ball_zero_iff] at hz
  exact probe_ne (by rw [← mul_div_assoc, div_lt_one (by linarith)]; linarith) hz.le

theorem power_wide (n : ℕ) : Wide fun z => z ^ n := ⟨2, one_lt_two, (differentiable_pow n).differentiableOn⟩

theorem wide_mild {F : ℂ → ℂ} (h : Wide F) : Mild F := h.good.continuous

/-- An analytic function that is zero in the middle has the average zero. -/
theorem none {G : ℂ → ℂ} (h : Wide G) (z : G 0 = 0) : ∫ θ, G (rim θ) ∂around = 0 := by rw [middle h.good, z]

section poles
variable {β : ℕ → ℂ} (fβ : Fast β) (real : ∀ k, conj (β k) = β k) {b : ℂ} (hb : ‖b‖ < 1)

omit real hb in
include real in
/-- With real coefficients the function commutes with the conjugation. -/
theorem lift_conj (z : ℂ) : lift β (conj z) = conj (lift β z) := by
  rw [lift, lift, ← Complex.exp_conj, ser, ser, Complex.conj_tsum]
  refine congrArg _ (tsum_congr fun k => ?_)
  rw [map_mul, map_pow, real]

include fβ hb

omit fβ in
theorem pole_mild : Mild fun z => (z - b)⁻¹ := (rim_continuous.sub continuous_const).inv₀ (rim_apart hb)

omit fβ in
theorem hidden_mild (n : ℕ) : Mild fun z => z ^ (n + 1) * probe (conj b) z := (Mild.pow _).mul (probe_wide (by rwa [RCLike.norm_conj])).good.continuous

/-- The two functions with a pole. -/
noncomputable def first : Circle := on (fun z => (z - b)⁻¹ * lift β z) ((pole_mild hb).mul (lift_mild fβ))
noncomputable def second (n : ℕ) : Circle := on (fun z => z ^ (n + 1) * probe (conj b) z * lift β z) ((hidden_mild hb n).mul (lift_mild fβ))

/-- What is left of them for many rows. -/
noncomputable def first' : Circle := on (fun z => (z - b)⁻¹ * lift β b) ((pole_mild hb).mul (Mild.const _))

omit hb in
theorem turn_mild : Mild fun z => lift β z * (conj (lift β z))⁻¹ := (lift_mild fβ).mul ((Complex.continuous_conj.comp (lift_mild fβ)).inv₀ fun _ => (map_ne_zero _).mpr (lift_ne β _))

noncomputable def second' (n : ℕ) : Circle := on (fun z => z ^ (n + 1) * probe (conj b) z * lift β b * (lift β z * (conj (lift β z))⁻¹)) (((hidden_mild hb n).mul (Mild.const _)).mul (turn_mild fβ))

theorem first_apart (n : ℕ) (j : Fin (n + 1)) : ⟪rows fβ n j, first' (β := β) hb⟫_ℂ = 0 := by
  rw [rows, first', on_inner]
  have w : Wide fun z => conj (lift β b) * (z ^ ((j : ℕ) + 1) * probe b z * lift β z) := (Wide.const _).mul (((power_wide _).mul (probe_wide hb)).mul fβ.lift)
  have z := none w (by simp)
  rw [← map_eq_zero (starRingEnd ℂ), ← integral_conj, ← z]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [pole_conj hb]
  simp only [map_mul, Complex.conj_conj]
  ring

theorem second_apart (n : ℕ) (j : Fin (n + 1)) : ⟪rows fβ n j, second' fβ hb n⟫_ℂ = 0 := by
  rw [rows, second', on_inner]
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  have w : Wide fun z => lift β b * (z ^ (n + 1 - j) * probe (conj b) z * lift β z) := (Wide.const _).mul (((power_wide _).mul (probe_wide hb')).mul fβ.lift)
  have k : n + 1 - (j : ℕ) ≠ 0 := by have := j.2; omega
  rw [← none w (by simp [k])]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  have u : conj (rim θ) ^ (j : ℕ) * rim θ ^ (j : ℕ) = 1 := by rw [← mul_pow, mul_comm, rim_conj, one_pow]
  have e : rim θ ^ (n + 1) = rim θ ^ (j : ℕ) * rim θ ^ (n + 1 - j) := by rw [← pow_add]; congr 1; have := j.2; omega
  have c : conj (lift β (rim θ)) * (conj (lift β (rim θ)))⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero _).mpr (lift_ne β _))
  rw [e, map_mul, map_pow]
  linear_combination (lift β b * (rim θ ^ (n + 1 - j) * probe (conj b) (rim θ) * lift β (rim θ))) * (conj (rim θ) ^ (j : ℕ) * rim θ ^ (j : ℕ) * c + u)

/-- The size of what is left. -/
noncomputable def left (β : ℕ → ℂ) (b : ℂ) : ℝ := ‖lift β b‖ ^ 2 * (1 - ‖b‖ ^ 2)⁻¹

omit fβ in
theorem first_norm : ‖first' (β := β) hb‖ ^ 2 = left β b := by
  rw [first', on_norm, left, ← probe_square hb, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [pole_conj hb, norm_mul, RCLike.norm_conj, norm_mul, rim_norm]
  ring

theorem second_norm (n : ℕ) : ‖second' fβ hb n‖ ^ 2 = left β b := by
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  have p := probe_square hb'
  rw [RCLike.norm_conj] at p
  rw [second', on_norm, left, ← p, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  have c : ‖lift β (rim θ)‖ * ‖lift β (rim θ)‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr (lift_ne β _))
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, RCLike.norm_conj, norm_pow, rim_norm, c]
  ring

/-- **The rest of the first function.** -/
theorem first_limit : Tendsto (fun n => rest (rows fβ n) (first fβ hb)) atTop (𝓝 (first' (β := β) hb)) := by
  obtain ⟨B, B0, hB⟩ := lift_bound fβ
  have g0 : 0 < 1 - ‖b‖ := by linarith
  have hF : Wide fun z => lift β b * lift (-β) z := (Wide.const _).mul fβ.neg.lift
  have one : lift β b * lift (-β) b = 1 := by rw [lift_neg, mul_inv_cancel₀ (lift_ne β b)]
  refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
  obtain ⟨N, hN⟩ := near_fixed hb hF one (ε := ε / (2 * B) * (1 - ‖b‖)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN (n + 1) (by omega)
  have s : rest (rows fβ n) (first fβ hb) - first' (β := β) hb = rest (rows fβ n) (first fβ hb - first' (β := β) hb) := by
    have a := rest_add (e := rows fβ n) (first fβ hb - first' (β := β) hb) (first' (β := β) hb)
    rw [sub_add_cancel, rest_all (first_apart fβ hb n)] at a
    rw [a, add_sub_cancel_right]
  rw [dist_eq_norm, s]
  refine (rest_least (rows_unit fβ n) _ fun j => -c j).trans_lt ?_
  have r : ∑ j, (-c j) • rows fβ n j = (-1 : ℂ) • ∑ j, c j • rows fβ n j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [r, rows_poly, first, first', on_smul, on_sub, on_sub]
  refine (on_small _ (C := ε / 2) (by positivity) fun θ => ?_).trans_lt (by linarith)
  have n1 := rim_apart hb θ
  have h0 := lift_ne β (rim θ)
  have e : (rim θ - b)⁻¹ * lift β (rim θ) - (rim θ - b)⁻¹ * lift β b - -1 * (poly c (rim θ) * lift β (rim θ)) = -((rim θ - b)⁻¹ * ((lift β b * lift (-β) (rim θ) - fixed b c (rim θ)) * lift β (rim θ))) := by
    rw [fixed, lift_neg]
    field_simp
    ring
  rw [e, norm_neg, norm_mul, norm_mul, norm_inv]
  have d : 1 - ‖b‖ ≤ ‖rim θ - b‖ := by
    have := norm_sub_norm_le (rim θ) b
    rwa [rim_norm] at this
  calc ‖rim θ - b‖⁻¹ * _ ≤ (1 - ‖b‖)⁻¹ * (ε / (2 * B) * (1 - ‖b‖) * B) := by
        refine mul_le_mul (inv_anti₀ g0 d) (mul_le_mul (hc _ (rim_norm θ).le) (hB θ) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = ε / 2 := by field_simp

include real in
/-- **The rest of the second function.** -/
theorem second_limit : Tendsto (fun n => rest (rows fβ n) (second fβ hb n) - second' fβ hb n) atTop (𝓝 0) := by
  obtain ⟨B, B0, hB⟩ := lift_bound fβ
  have g0 : 0 < 1 - ‖b‖ := by linarith
  have hF : Wide fun z => lift β b * lift (-β) z := (Wide.const _).mul fβ.neg.lift
  have one : lift β b * lift (-β) b = 1 := by rw [lift_neg, mul_inv_cancel₀ (lift_ne β b)]
  refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
  obtain ⟨N, hN⟩ := near_fixed hb hF one (ε := ε / (2 * B) * (1 - ‖b‖)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN (n + 1) (by omega)
  have s : rest (rows fβ n) (second fβ hb n) - second' fβ hb n = rest (rows fβ n) (second fβ hb n - second' fβ hb n) := by
    have a := rest_add (e := rows fβ n) (second fβ hb n - second' fβ hb n) (second' fβ hb n)
    rw [sub_add_cancel, rest_all (second_apart fβ hb n)] at a
    rw [a, add_sub_cancel_right]
  have mc : Mild fun z => z ^ n * poly c (conj z) * lift β z := by
    refine ((Mild.pow n).mul ?_).mul (lift_mild fβ)
    exact continuous_finset_sum _ fun k _ => continuous_const.mul ((Complex.continuous_conj.comp rim_continuous).pow _)
  obtain ⟨d, hd⟩ := rows_back fβ c mc
  rw [dist_zero_right, s]
  refine (rest_least (rows_unit fβ n) _ fun j => -d j).trans_lt ?_
  have r : ∑ j, (-d j) • rows fβ n j = (-1 : ℂ) • ∑ j, d j • rows fβ n j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [r, hd, second, second', on_smul, on_sub, on_sub]
  refine (on_small _ (C := ε / 2) (by positivity) fun θ => ?_).trans_lt (by linarith)
  have n1 : 1 - b * rim θ ≠ 0 := by simpa using probe_rim (b := conj b) (by rwa [RCLike.norm_conj]) θ
  have h0 := (map_ne_zero (starRingEnd ℂ)).mpr (lift_ne β (rim θ))
  have u := rim_conj θ
  have e : rim θ ^ (n + 1) * probe (conj b) (rim θ) * lift β (rim θ) - rim θ ^ (n + 1) * probe (conj b) (rim θ) * lift β b * (lift β (rim θ) * (conj (lift β (rim θ)))⁻¹) - -1 * (rim θ ^ n * poly c (conj (rim θ)) * lift β (rim θ)) = -(rim θ ^ (n + 1) * ((1 - b * rim θ)⁻¹ * ((lift β b * lift (-β) (conj (rim θ)) - fixed b c (conj (rim θ))) * lift β (rim θ)))) := by
    rw [fixed, lift_neg, lift_conj real, probe, Complex.conj_conj]
    field_simp
    linear_combination -(lift β (rim θ) * rim θ ^ n * poly c (conj (rim θ)) * conj (lift β (rim θ))) * u
  rw [e, norm_neg, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, rim_norm, one_pow, one_mul]
  have d : 1 - ‖b‖ ≤ ‖1 - b * rim θ‖ := by
    have := norm_sub_norm_le 1 (b * rim θ)
    rwa [norm_mul, rim_norm, norm_one, mul_one] at this
  calc ‖1 - b * rim θ‖⁻¹ * _ ≤ (1 - ‖b‖)⁻¹ * (ε / (2 * B) * (1 - ‖b‖) * B) := by
        refine mul_le_mul (inv_anti₀ g0 d) (mul_le_mul (hc _ (by rw [RCLike.norm_conj]; exact (rim_norm θ).le)) (hB θ) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = ε / 2 := by field_simp

/-- The first remainder is orthogonal to the second function. -/
theorem cross_none (n : ℕ) : ⟪first' (β := β) hb, second fβ hb n⟫_ℂ = 0 := by
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  rw [first', second, on_inner]
  have w : Wide fun z => conj (lift β b) * (z ^ (n + 2) * probe b z * (probe (conj b) z * lift β z)) := (Wide.const _).mul (((power_wide _).mul (probe_wide hb)).mul ((probe_wide hb').mul fβ.lift))
  rw [← none w (by simp)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [pole_conj hb]
  simp only [map_mul, Complex.conj_conj]
  ring

theorem second_bound : ∃ B : ℝ, ∀ n, ‖second fβ hb n‖ ≤ B := by
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn ((probe_wide hb').mul fβ.lift).good.continuousOn_ball
  refine ⟨max C 0, fun n => on_small _ (le_max_right _ _) fun θ => ?_⟩
  rw [mul_assoc, norm_mul, norm_pow, rim_norm, one_pow, one_mul]
  exact (hC _ (rim_mem θ)).trans (le_max_left _ _)

/-! ### The functionals -/

/-- The number in front. -/
noncomputable def lever (β : ℕ → ℂ) (b : ℂ) : ℂ := b / (1 - b ^ 2) * lift β b

/-- The vectors that give the coefficients at the two poles. -/
noncomputable def third : Circle := on (fun z => conj (lever β b) * probe b z) ((Mild.const _).mul (probe_wide hb).good.continuous)

theorem fourth_mild (n : ℕ) : Mild fun z => z ^ n * (conj (lever β b) * probe b (conj z) * lift β (conj z)) * lift (-β) z := by
  have c : ∀ {F : ℂ → ℂ}, Wide F → Continuous fun θ => F (conj (rim θ)) := fun h => h.good.continuousOn_ball.comp_continuous (Complex.continuous_conj.comp rim_continuous) fun θ => by
    rw [mem_closedBall_zero_iff, RCLike.norm_conj, rim_norm]
  have m : Mild fun z => conj (lever β b) * probe b (conj z) * lift β (conj z) := (continuous_const.mul (c (probe_wide hb))).mul (c fβ.lift)
  exact ((Mild.pow n).mul m).mul (lift_mild fβ.neg)

noncomputable def fourth (n : ℕ) : Circle := on _ (fourth_mild fβ hb n)

theorem third_limit : Tendsto (fun n => rest (rows fβ.neg n) (third (β := β) hb)) atTop (𝓝 0) := by
  have w : Wide fun z => conj (lever β b) * probe b z * lift β z := ((Wide.const _).mul (probe_wide hb)).mul fβ.lift
  have t := rest_wide fβ.neg w ((wide_mild w).mul (lift_mild fβ.neg))
  refine t.congr fun n => congrArg _ (on_same _ _ fun θ => ?_)
  rw [lift_neg, mul_assoc, mul_inv_cancel₀ (lift_ne β _), mul_one]

theorem fourth_limit : Tendsto (fun n => rest (rows fβ.neg n) (fourth fβ hb n)) atTop (𝓝 0) :=
  rest_back fβ.neg (((Wide.const _).mul (probe_wide hb)).mul fβ.lift) (fourth_mild fβ hb)

/-- The size of the functionals. -/
noncomputable def right (β : ℕ → ℂ) (b : ℂ) : ℝ := ‖lever β b‖ ^ 2 * (1 - ‖b‖ ^ 2)⁻¹

omit fβ in
theorem third_norm : ‖third (β := β) hb‖ ^ 2 = right β b := by
  rw [third, on_norm, right, ← probe_square hb, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [norm_mul, RCLike.norm_conj, mul_pow]

include real in
theorem fourth_norm (n : ℕ) : ‖fourth fβ hb n‖ ^ 2 = right β b := by
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  have p := probe_square hb'
  rw [RCLike.norm_conj] at p
  rw [fourth, on_norm, right, ← p, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  have c : ‖lift β (rim θ)‖ * ‖lift β (rim θ)‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr (lift_ne β _))
  have q : probe b (conj (rim θ)) = conj (probe (conj b) (rim θ)) := by simp [probe]
  rw [lift_neg, lift_conj real, q]
  simp only [norm_mul, norm_inv, RCLike.norm_conj, norm_pow, rim_norm, one_pow, one_mul]
  linear_combination (‖lever β b‖ ^ 2 * ‖probe (conj b) (rim θ)‖ ^ 2) * (‖lift β (rim θ)‖ * ‖lift β (rim θ)‖⁻¹ + 1) * c

omit hb in
/-- High powers are orthogonal to an analytic function in the limit. -/
theorem fades {F : ℂ → ℂ} (w : Wide F) (mk : ∀ n : ℕ, Mild fun z => z ^ n * lift (-β) z) : Tendsto (fun n => ⟪on F (wide_mild w), on _ (mk n)⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨B, B0, hB⟩ := lift_bound fβ.neg
  refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
  obtain ⟨N, hN⟩ := near_poly w (ε := ε / (2 * B)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := hN n hn
  have z : ⟪on (poly c) (poly_mild c), on _ (mk n)⟫_ℂ = 0 := by
    rw [on_inner]
    have s : Wide fun z => ∑ k : Fin n, conj (c k) * (z ^ (n - k) * lift (-β) z) := by
      obtain ⟨R, hR, d⟩ := fβ.neg.lift
      exact ⟨R, hR, DifferentiableOn.fun_sum fun k _ => (differentiableOn_const _).mul (((differentiable_pow _).differentiableOn).mul d)⟩
    rw [← none s (Finset.sum_eq_zero fun k _ => by rw [zero_pow (by have := k.2; omega), zero_mul, mul_zero])]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    beta_reduce
    rw [poly, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have u : conj (rim θ) ^ (k : ℕ) * rim θ ^ (k : ℕ) = 1 := by rw [← mul_pow, mul_comm, rim_conj, one_pow]
    have p : rim θ ^ n = rim θ ^ (k : ℕ) * rim θ ^ (n - k) := by rw [← pow_add]; congr 1; have := k.2; omega
    rw [p, map_mul, map_pow]
    linear_combination (conj (c k) * (rim θ ^ (n - k) * lift (-β) (rim θ))) * u
  have md : Mild fun z => F z - poly c z := Continuous.sub (wide_mild w) (poly_mild c)
  have a1 : ‖on _ md‖ ≤ ε / (2 * B) := on_small md (by positivity) fun θ => hc _ (rim_norm θ).le
  have a2 : ‖on _ (mk n)‖ ≤ B := on_small (mk n) B0.le fun θ => by
    rw [norm_mul, norm_pow, rim_norm, one_pow, one_mul]
    exact hB θ
  have e : ⟪on F (wide_mild w), on _ (mk n)⟫_ℂ = ⟪on _ md, on _ (mk n)⟫_ℂ := by
    rw [← on_sub (wide_mild w) (poly_mild c), inner_sub_left, z, sub_zero]
  rw [dist_zero_right, e]
  refine (norm_inner_le_norm _ _).trans_lt ((mul_le_mul a1 a2 (norm_nonneg _) (by positivity)).trans_lt ?_)
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

include real in
/-- The two vectors become orthogonal. -/
theorem third_fourth : Tendsto (fun n => ⟪third (β := β) hb, fourth fβ hb n⟫_ℂ) atTop (𝓝 0) := by
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  have w : Wide fun z => probe b z * probe (conj b) z * lift β z := ((probe_wide hb).mul (probe_wide hb')).mul fβ.lift
  have mk : ∀ n : ℕ, Mild fun z => z ^ n * lift (-β) z := fun n => (Mild.pow n).mul (lift_mild fβ.neg)
  have e : ∀ n, ⟪third (β := β) hb, fourth fβ hb n⟫_ℂ = (lever β b * conj (lever β b)) * ⟪on _ (wide_mild w), on _ (mk n)⟫_ℂ := fun n => by
    rw [third, fourth, on_inner, on_inner, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    beta_reduce
    have q : probe b (conj (rim θ)) = conj (probe (conj b) (rim θ)) := by simp [probe]
    rw [lift_conj real, q]
    simp only [map_mul, Complex.conj_conj]
    ring
  simp only [e]
  simpa using (fades fβ w mk).const_mul (lever β b * conj (lever β b))

/-- The coefficient at the pole `b`. -/
theorem third_rows (n : ℕ) (k : Fin (n + 1)) : ⟪third (β := β) hb, rows fβ.neg n k⟫_ℂ = b / (1 - b ^ 2) * b ^ (k : ℕ) := by
  rw [third, rows, on_inner]
  have r := reproduce hb ((power_wide k).mul fβ.neg.lift).good
  have h0 := lift_ne β b
  calc _ = ∫ θ, lever β b * (conj (probe b (rim θ)) * (rim θ ^ (k : ℕ) * lift (-β) (rim θ))) ∂around := by
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        beta_reduce
        rw [map_mul, Complex.conj_conj, mul_assoc]
    _ = _ := by
        rw [integral_const_mul, r, lift_neg, lever]
        field_simp

include real in
/-- The coefficient at the pole `1/b`. -/
theorem fourth_rows (n : ℕ) (k : Fin (n + 1)) : ⟪fourth fβ hb n, rows fβ.neg n k⟫_ℂ = b / (1 - b ^ 2) * b ^ (n - k) := by
  have hb' : ‖conj b‖ < 1 := by rwa [RCLike.norm_conj]
  rw [fourth, rows, on_inner]
  have r := congrArg conj (reproduce hb' ((power_wide (n - k)).mul fβ.neg.lift).good)
  have h0 := lift_ne β b
  calc _ = ∫ θ, lever β b * conj (conj (probe (conj b) (rim θ)) * (rim θ ^ (n - k) * lift (-β) (rim θ))) ∂around := by
        refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
        beta_reduce
        have q : probe b (conj (rim θ)) = conj (probe (conj b) (rim θ)) := by simp [probe]
        have u : conj (rim θ) ^ (k : ℕ) * rim θ ^ (k : ℕ) = 1 := by rw [← mul_pow, mul_comm, rim_conj, one_pow]
        have p : conj (rim θ) ^ n = conj (rim θ) ^ (k : ℕ) * conj (rim θ) ^ (n - k) := by rw [← pow_add]; congr 1; have := k.2; omega
        have c : lift β (rim θ) * (lift β (rim θ))⁻¹ = 1 := mul_inv_cancel₀ (lift_ne β _)
        rw [lift_conj real, q, lift_neg]
        simp only [map_mul, map_pow, map_inv₀, Complex.conj_conj]
        rw [p]
        linear_combination (lever β b * probe (conj b) (rim θ) * conj (rim θ) ^ (n - k) * (conj (lift β (rim θ)))⁻¹) * (conj (rim θ) ^ (k : ℕ) * rim θ ^ (k : ℕ) * c + u)
    _ = _ := by
        rw [integral_const_mul, integral_conj, r, map_mul, lift_neg, map_inv₀, lift_conj real, map_pow, Complex.conj_conj, Complex.conj_conj, lever]
        field_simp
end poles

#print axioms mild_mem
#print axioms on_inner
#print axioms on_same
#print axioms on_norm
#print axioms on_small
#print axioms on_sub
#print axioms on_smul
#print axioms on_add
#print axioms on_zero
#print axioms on_sum
#print axioms lift_mild
#print axioms lift_neg
#print axioms lift_ne
#print axioms rows_table
#print axioms rows_unit
#print axioms rows_poly
#print axioms rows_back
#print axioms lift_bound
#print axioms rim_norm
#print axioms rest_wide
#print axioms rest_back
#print axioms rim_apart
#print axioms probe_rim
#print axioms pole_conj
#print axioms probe_wide
#print axioms power_wide
#print axioms wide_mild
#print axioms none
#print axioms lift_conj
#print axioms pole_mild
#print axioms hidden_mild
#print axioms turn_mild
#print axioms first_apart
#print axioms second_apart
#print axioms first_norm
#print axioms second_norm
#print axioms first_limit
#print axioms second_limit
#print axioms cross_none
#print axioms second_bound
#print axioms fourth_mild
#print axioms third_limit
#print axioms fourth_limit
#print axioms third_norm
#print axioms fourth_norm
#print axioms fades
#print axioms third_fourth
#print axioms third_rows
#print axioms fourth_rows
end Twofold
