import Faithful
import Emergent

/- **The energy per unit length.** For cylindrical waves the energy per unit length, which also gives the deficit angle far away, is a constant times `1 - exp(-rE)`. Here `E` moves the axis in time, and `r` is a positive number that depends on the units. So it is a constant times one minus a damping. For every `r` it is never negative, it stays below the constant, and it is zero only in the vacuum. -/
namespace Deficit
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Emergent
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem damp_short {r : ℝ} (h : 0 ≤ r) (x : Space) : ‖damp r h x‖ ≤ ‖x‖ := by
  refine into_dense.induction_on (p := fun x => ‖damp r h x‖ ≤ ‖x‖) x (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
  show ‖damp r h (into q)‖ ≤ ‖into q‖
  rw [damp_into, into.norm_map, into.norm_map]
  exact shorter h q

/-- The mean value of a damping is the length of a state that is damped half as much. -/
theorem damp_mean {r : ℝ} (h : 0 ≤ r) (x : Space) : ⟪x, damp (2 * r) (by linarith) x⟫_ℂ = ((‖damp r h x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← damp_twice h, ← damp_inner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The energy per unit length in units of its bound: `1 - exp(-2 r E)`. -/
noncomputable def lost {r : ℝ} (h : 0 < r) (x : Space) : Space := x - damp (2 * r) (by linarith) x

theorem lost_mean {r : ℝ} (h : 0 < r) (x : Space) : ⟪x, lost h x⟫_ℂ = ((‖x‖ ^ 2 - ‖damp r h.le x‖ ^ 2 : ℝ) : ℂ) := by
  rw [lost, inner_sub_right, damp_mean h.le, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- **The energy per unit length is never negative.** -/
theorem lost_nonneg {r : ℝ} (h : 0 < r) (x : Space) : 0 ≤ (⟪x, lost h x⟫_ℂ).re := by
  rw [lost_mean, Complex.ofReal_re]
  have := pow_le_pow_left₀ (norm_nonneg _) (damp_short h.le x) 2
  linarith

/-- **It stays below its bound**: the deficit angle does not close the space. -/
theorem lost_bounded {r : ℝ} (h : 0 < r) {x : Space} (x0 : x ≠ 0) : (⟪x, lost h x⟫_ℂ).re < ‖x‖ ^ 2 := by
  rw [lost_mean, Complex.ofReal_re]
  have : 0 < ‖damp r h.le x‖ := norm_pos_iff.mpr fun z => x0 (damp_injective _ z)
  have := pow_pos this 2
  linarith

/-- In the long run every damped state goes over into its vacuum part. -/
theorem damp_far {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (big : Tendsto s atTop atTop) (r : Waves) (x : Space) : Tendsto (fun n => ⟪into r, damp (s n) (hs n) x⟫_ℂ) atTop (𝓝 (⟪r, empty⟫_ℂ * ⟪into empty, x⟫_ℂ)) := by
  have g : Tendsto (fun n => ‖(ahead (s n) (hs n)).1‖) atTop atTop := by
    have : (fun n => ‖(ahead (s n) (hs n)).1‖) = s := by
      funext n
      rw [ahead, Complex.norm_real, Real.norm_of_nonneg (hs n)]
    rw [this]
    exact big
  rw [Metric.tendsto_nhds]
  intro ε e
  set C := ‖into r‖ + ‖⟪r, empty⟫_ℂ‖ + 1
  have cp : 0 < C := by positivity
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp into_dense x (ε / (2 * C)) (by positivity)
  rw [dist_eq_norm] at hq
  filter_upwards [Metric.tendsto_nhds.mp (far g r q) (ε / 2) (by positivity)] with n hn
  rw [dist_eq_norm] at hn ⊢
  have a : ⟪into r, damp (s n) (hs n) (into q)⟫_ℂ = ⟪r, slide (ahead (s n) (hs n)) q⟫_ℂ := by rw [damp_into, into.inner_map_map]
  have b : ⟪into empty, into q⟫_ℂ = ⟪empty, q⟫_ℂ := into.inner_map_map _ _
  have one : ‖into empty‖ = 1 := by rw [into.norm_map, empty_length]
  have e1 : ‖⟪into r, damp (s n) (hs n) x - damp (s n) (hs n) (into q)⟫_ℂ‖ ≤ ‖into r‖ * ‖x - into q‖ := by
    rw [← map_sub]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (damp_short _ _) (norm_nonneg _))
  have e2 : ‖⟪r, empty⟫_ℂ * ⟪into empty, into q - x⟫_ℂ‖ ≤ ‖⟪r, empty⟫_ℂ‖ * ‖x - into q‖ := by
    rw [norm_mul, norm_sub_rev x]
    exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by rw [one, one_mul])) (norm_nonneg _)
  have t : ⟪into r, damp (s n) (hs n) x⟫_ℂ - ⟪r, empty⟫_ℂ * ⟪into empty, x⟫_ℂ = ⟪into r, damp (s n) (hs n) x - damp (s n) (hs n) (into q)⟫_ℂ + (⟪r, slide (ahead (s n) (hs n)) q⟫_ℂ - ⟪r, empty⟫_ℂ * ⟪empty, q⟫_ℂ) + ⟪r, empty⟫_ℂ * ⟪into empty, into q - x⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right, a, b]
    ring
  rw [t]
  have t1 : (‖into r‖ + ‖⟪r, empty⟫_ℂ‖) * ‖x - into q‖ ≤ C * ‖x - into q‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have t2 : C * ‖x - into q‖ < ε / 2 := by
    have := mul_lt_mul_of_pos_left hq cp
    have e : C * (ε / (2 * C)) = ε / 2 := by field_simp
    rwa [e] at this
  refine (norm_add₃_le).trans_lt ?_
  linarith [add_mul ‖into r‖ ‖⟪r, empty⟫_ℂ‖ ‖x - into q‖]

/-- **The energy is zero only in the vacuum.** -/
theorem lost_zero {r : ℝ} (r0 : 0 < r) {x : Space} (h : (⟪x, lost r0 x⟫_ℂ).re = 0) : x = ⟪into empty, x⟫_ℂ • into empty := by
  rw [lost_mean, Complex.ofReal_re] at h
  -- a damping that takes no length away does nothing
  have two : (0 : ℝ) ≤ 2 * r := by linarith
  have fix : damp (2 * r) two x = x := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    refine le_antisymm ?_ (sq_nonneg _)
    have m : RCLike.re ⟪damp (2 * r) two x, x⟫_ℂ = ‖damp r r0.le x‖ ^ 2 := by
      rw [damp_inner, damp_mean r0.le]
      exact Complex.ofReal_re _
    rw [norm_sub_sq (𝕜 := ℂ), m]
    have := pow_le_pow_left₀ (norm_nonneg _) (damp_short two x) 2
    linarith
  have p : ∀ n : ℕ, (0 : ℝ) ≤ 2 ^ n * (2 * r) := fun n => by positivity
  have all : ∀ n : ℕ, damp (2 ^ n * (2 * r)) (p n) x = x := fun n => by
    induction n with
    | zero =>
      convert fix using 2
      norm_num
    | succ n ih =>
      have t := damp_twice (p n) x
      rw [ih, ih] at t
      conv_rhs => rw [t]
      congr 2
      ring
  have big : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (2 * r)) atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith)
  have key : ∀ r : Waves, ⟪into r, x⟫_ℂ = ⟪into r, ⟪into empty, x⟫_ℂ • into empty⟫_ℂ := fun r => by
    have := damp_far p big r x
    simp only [all] at this
    rw [tendsto_nhds_unique tendsto_const_nhds this, inner_smul_right, into.inner_map_map, mul_comm]
  have f : (fun v => ⟪v, x⟫_ℂ) = fun v => ⟪v, ⟪into empty, x⟫_ℂ • into empty⟫_ℂ := into_dense.equalizer (by fun_prop) (by fun_prop) (funext key)
  exact ext_inner_left ℂ fun v => congrFun f v

#print axioms damp_short
#print axioms damp_mean
#print axioms lost_mean
#print axioms lost_nonneg
#print axioms lost_bounded
#print axioms damp_far
#print axioms lost_zero
end Deficit
