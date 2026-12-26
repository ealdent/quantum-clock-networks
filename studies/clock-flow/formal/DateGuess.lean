import ClockFlow.Latch
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Date guessing from any measurement. Synthesize each date from other
dates using a common finite filter. The number of distinct destination
dates, not the number of translates of the filter, bounds the budget. -/
noncomputable section
namespace ClockFlow.DateGuess
open Finset
variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I S J : Finset ℤ} {A : ℤ → H →ₗ[ℂ] E} {v : ℤ → H} {a : ℤ → ℂ} {r : ℝ}

def filterState (v : ℤ → H) (a : ℤ → ℂ) (S : Finset ℤ) (i : ℤ) :=
  ∑ d ∈ S, a d • v (i+d)

theorem cost (i : ℤ) (B : H →ₗ[ℂ] E) :
    ‖B (filterState v a S i)‖^2 ≤
    (∑ d ∈ S, ‖a d‖^2) * ∑ d ∈ S, ‖B (v (i+d))‖^2 := by
  rw [filterState,map_sum]
  have h := norm_sum_le S (fun d => B (a d • v (i+d)))
  simp only [map_smul,norm_smul] at h ⊢
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun d => ‖a d‖) (fun d => ‖B (v (i+d))‖))

theorem accounting (budget : ∀ k ∈ J, ∑ i ∈ I, ‖A i (v k)‖^2 ≤ 1)
    (cover : ∀ i ∈ I, ∀ d ∈ S, i+d ∈ J) :
    ∑ i ∈ I, ∑ d ∈ S, ‖A i (v (i+d))‖^2 ≤ (J.card:ℝ) := by
  calc
    _ ≤ ∑ i ∈ I, ∑ k ∈ J, ‖A i (v k)‖^2 := by
      refine sum_le_sum fun i hi => ?_
      have sub : S.image (fun d => i+d) ⊆ J := by
        intro k hk
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
        exact cover i hi d hd
      have g := sum_le_sum_of_subset_of_nonneg (f := fun k => ‖A i (v k)‖^2)
        sub (fun _ _ _ => sq_nonneg _)
      rw [sum_image (fun _ _ _ _ h => add_left_cancel h)] at g
      exact g
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_sum budget

theorem recover (shrinks : ∀ i ∈ I, ∀ x, ‖A i x‖ ≤ ‖x‖)
    (budget : ∀ k ∈ J, ∑ i ∈ I, ‖A i (v k)‖^2 ≤ 1)
    (cover : ∀ i ∈ I, ∀ d ∈ S, i+d ∈ J)
    (approx : ∀ i ∈ I, ‖v i - filterState v a S i‖^2 ≤ r) :
    ∑ i ∈ I, ‖A i (v i)‖^2 ≤
      (I.card:ℝ)*(2*r) + 2*(∑ d ∈ S, ‖a d‖^2)*J.card := by
  calc
    _ ≤ ∑ i ∈ I, (2*r + 2*(∑ d ∈ S, ‖a d‖^2)* ∑ d ∈ S, ‖A i (v (i+d))‖^2) := by
      refine sum_le_sum fun i hi => ?_
      have small := (pow_le_pow_left₀ (norm_nonneg _) (shrinks i hi _) 2).trans (approx i hi)
      rw [map_sub] at small
      have u := norm_le_norm_sub_add (A i (v i)) (A i (filterState v a S i))
      have g := pow_le_pow_left₀ (norm_nonneg _) u 2
      have f := cost (a := a) (v := v) (S := S) i (A i)
      nlinarith only [g, small, f, sq_nonneg (‖A i (v i)-A i (filterState v a S i)‖ -
        ‖A i (filterState v a S i)‖)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (accounting budget cover) (by positivity))

theorem no_click (B : H →ₗ[ℂ] E) (v : ℤ → H) (i : ℤ)
    (contract : ∀ x, ‖B x‖ ≤ ‖x‖) (unambiguous : ∀ j, i < j → B (v j) = 0)
    (dense : ∀ ε : ℝ, 0 < ε → ∃ (S : Finset ℤ) (a : ℤ → ℂ),
      (∀ d ∈ S, 0 < d) ∧ ‖v i - filterState v a S i‖ < ε) : B (v i) = 0 := by
  by_contra h
  obtain ⟨s, w, pos, small⟩ := dense _ (norm_pos_iff.mpr h)
  have z : B (filterState v w s i) = 0 := by
    rw [filterState,map_sum]
    exact sum_eq_zero fun d hd => by rw [map_smul,unambiguous _ (by linarith [pos d hd]),smul_zero]
  have bad := (contract _).trans_lt small
  rw [map_sub, z, sub_zero] at bad
  exact (lt_irrefl _ bad)

end ClockFlow.DateGuess
