import SplitLimitBase

/-! # A scalar trace estimate using fixed dyadic cutoffs -/
noncomputable section
namespace ADM.Split.Clock
open Finset Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {a : ℕ → ℕ → ℝ} {y : ℕ → ℝ} {r : ℕ}

/-- For one fixed block only a finite intersection of eventual statements
is needed. The index after which the estimate holds may depend on m. -/
private theorem block (ha : ∀ k j, 0 ≤ a k j)
    (hp : ∀ k ≥ r, ∀ᶠ j in atTop, y j ≤ ((k:ℝ)+2) * a k j)
    {m : ℕ} (hm : 0 < m) (hr : r ≤ m) :
    ∀ᶠ j in atTop, y j ≤ 3 * ∑ i ∈ range m, a (m+i) j := by
  have hu : ∀ᶠ j in atTop, ∀ i ∈ range m,
      y j ≤ (((m+i:ℕ):ℝ)+2) * a (m+i) j :=
    (eventually_all_finset _).mpr fun i _ => hp _ (by omega)
  filter_upwards [hu] with j hj
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by positivity)).mp
  calc
    _ = ∑ _i ∈ range m, y j := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ i ∈ range m, (3*(m:ℝ)) * a (m+i) j := by
      apply sum_le_sum
      intro i hi
      have h : ((m+i:ℕ):ℝ)+2 ≤ 3*(m:ℝ) := by
        exact_mod_cast (show m+i+2 ≤ 3*m by have := mem_range.mp hi; omega)
      exact (hj i hi).trans (mul_le_mul_of_nonneg_right h (ha _ _))
    _ = _ := by rw [←Finset.mul_sum]; ring

theorem dyadic (ha : ∀ k j, 0 ≤ a k j) (hr : 0 < r)
    (hp : ∀ k ≥ r, ∀ᶠ j in atTop, y j ≤ ((k:ℝ)+2) * a k j) (t : ℕ) :
    ∀ᶠ j in atTop, (t:ℝ) * y j ≤ 3 * ∑ k ∈ range (r*2^t), a k j := by
  induction t with
  | zero =>
    refine Eventually.of_forall fun j => ?_
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ha _ _)
  | succ t ih =>
    have ht : r ≤ r*2^t := Nat.le_mul_of_pos_right r (by positivity)
    filter_upwards [ih,block ha hp (hr.trans_le ht) ht] with j hj hb
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,←mul_assoc,mul_two,sum_range_add,mul_add]
    exact add_le_add hj hb

/-- A uniformly bounded trace and an eventual family of boundary estimates
force every such lower bound y to become arbitrarily small. -/
theorem dyadic_small (ha : ∀ k j, 0 ≤ a k j) (hr : 0 < r)
    (hp : ∀ k ≥ r, ∀ᶠ j in atTop, y j ≤ ((k:ℝ)+2) * a k j)
    {C : ℝ} (hB : ∀ m : ℕ, ∀ᶠ j in atTop, ∑ k ∈ range m, a k j ≤ C)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, y j < ε := by
  obtain ⟨t,ht⟩ := exists_nat_gt (3*C/ε)
  filter_upwards [dyadic ha hr hp t,hB (r*2^t)] with j hj hb
  by_contra! h
  have hu := (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)).trans hj
  exact (not_le_of_gt ((div_lt_iff₀ hε).mp ht))
    (hu.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))

#print axioms dyadic
#print axioms dyadic_small
end ADM.Split.Clock
