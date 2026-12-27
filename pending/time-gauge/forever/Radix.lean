import Bracket
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- The root of 1 + K exists if K is small, and it is near 1. It is the limit of the steps
   P ↦ (K - P²)/2, and the root is 1 + P. -/
namespace Radix
open Filter Topology

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- One step. -/
noncomputable def next (K P : R) : R := (1 / 2 : ℂ) • (K - P * P)

theorem next_le {K P : R} (small : ‖K‖ ≤ 1 / 2) (hP : ‖P‖ ≤ 1 / 2) : ‖next K P‖ ≤ 1 / 2 := by
  have h1 := norm_sub_le K (P * P)
  have h2 := (norm_mul_le P P).trans (mul_le_mul hP hP (norm_nonneg _) (by norm_num))
  unfold next; rw [norm_smul]; norm_num; linarith

theorem next_near {K P T : R} (hP : ‖P‖ ≤ 1 / 2) (hT : ‖T‖ ≤ 1 / 2) : ‖next K P - next K T‖ ≤ 1 / 2 * ‖P - T‖ := by
  have e : next K P - next K T = (1 / 2 : ℂ) • ((T - P) * P + T * (T - P)) := by
    unfold next; rw [← smul_sub]; congr 1; noncomm_ring
  have h1 := norm_add_le ((T - P) * P) (T * (T - P))
  have h2 := (norm_mul_le (T - P) P).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
  have h3 := (norm_mul_le T (T - P)).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  rw [e, norm_smul, norm_sub_rev P T]; norm_num; linarith

/-- The steps from 0. -/
noncomputable def step (K : R) : ℕ → R
  | 0 => 0
  | n + 1 => next K (step K n)

theorem exists_root [CompleteSpace R] [StarRing R] [ContinuousStar R] [StarModule ℂ R] {K : R} (sa : star K = K) (small : ‖K‖ ≤ 1 / 2) :
    ∃ B : R, star B = B ∧ B * B = 1 + K ∧ ‖B - 1‖ ≤ 1 / 2 := by
  have le : ∀ n, ‖step K n‖ ≤ 1 / 2 := fun n => by
    induction n with
    | zero => simp [step]
    | succ n ih => exact next_le small ih
  have near : ∀ n, dist (step K n) (step K (n + 1)) ≤ 1 / 2 * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => rw [dist_eq_norm, step, zero_sub, norm_neg, pow_zero, mul_one]; exact le 1
    | succ n ih =>
      rw [dist_eq_norm] at ih ⊢
      calc _ = ‖next K (step K n) - next K (step K (n + 1))‖ := rfl
        _ ≤ 1 / 2 * ‖step K n - step K (n + 1)‖ := next_near (le n) (le (n + 1))
        _ ≤ 1 / 2 * (1 / 2 * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) near)
  have sq : next K P = P := by
    have h1 : Tendsto (fun n => step K (n + 1)) atTop (𝓝 P) := hP.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n => next K (step K n)) atTop (𝓝 (next K P)) := (tendsto_const_nhds.sub (hP.mul hP)).const_smul (1 / 2 : ℂ)
    exact tendsto_nhds_unique h2 h1
  have st : ∀ n, star (step K n) = step K n := fun n => by
    induction n with
    | zero => simp [step]
    | succ n ih =>
      change star (next K (step K n)) = next K (step K n)
      have c : star (1 / 2 : ℂ) = 1 / 2 := by
        change starRingEnd ℂ _ = _; rw [map_div₀, map_one, map_ofNat]
      unfold next; rw [star_smul, star_sub, star_mul, ih, sa, c]
  have sP : star P = P := tendsto_nhds_unique (((continuous_star.tendsto P).comp hP).congr fun n => st n) hP
  have two : K = P + P + P * P := by
    have : (2 : ℂ) • next K P = K - P * P := by unfold next; rw [smul_smul]; norm_num
    rw [sq, two_smul] at this; rw [this]; abel
  refine ⟨1 + P, by rw [star_add, star_one, sP], by rw [two]; noncomm_ring, ?_⟩
  rw [add_sub_cancel_left]
  exact le_of_tendsto' hP.norm le

#print axioms exists_root
end Radix
