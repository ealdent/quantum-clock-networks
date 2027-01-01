import GowdyVolumeUVShortBase
import GowdyWeylAction
import Mathlib.Analysis.PSeries

/-! # Products near harmonic phases

The first m factors follow the accumulated phase. From index m on,
the error is bounded directly by a telescoping reciprocal tail.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open Weyl (phase phase_norm phase_add phase_zero)

theorem partial_tendsto : Tendsto «partial» atTop atTop :=
  Real.tendsto_sum_range_one_div_nat_succ_atTop

theorem partial_succ (m : ℕ) : «partial» (m+1) = «partial» m + 1 / ((m:ℝ)+1) :=
  Finset.sum_range_succ _ _

theorem partial_phase_succ {k : ℝ} (hk : k ≠ 0) (a b : ℝ) (n : ℕ) :
    phase (-(k * (delta a b * «partial» (n+1)))) =
      phase (-(k * (delta a b * «partial» n))) * phase (-(theta (omega k n) a b)) := by
  rw [partial_succ, mul_add, mul_add, neg_add, phase_add, theta_omega hk]

private theorem product_step {x y r s : ℂ} (hr : ‖r‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x*r - y*s‖ ≤ ‖x-y‖ + ‖r-s‖ := by
  rw [show x*r-y*s = (x-y)*r + y*(r-s) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hr)
    (mul_le_of_le_one_left (norm_nonneg _) hy)

theorem partial_product {k a b D : ℝ} {f : ℕ → ℂ} (hk : k ≠ 0) (hf : ∀ n, ‖f n‖ ≤ 1)
    (h : ∀ n, ‖f n - phase (-(theta (omega k n) a b))‖ ≤ D) (m : ℕ) :
    ‖(∏ n ∈ Finset.range m, f n) - phase (-(k * (delta a b * «partial» m)))‖ ≤ (m:ℝ)*D := by
  induction m with
  | zero => simp [«partial», phase_zero]
  | succ n ih =>
    rw [Finset.prod_range_succ, partial_phase_succ hk, Nat.cast_succ, add_mul, one_mul]
    exact (product_step (hf n) (phase_norm _).le).trans (add_le_add ih (h n))

private theorem upper_sum {D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : 0 < n) :
    D / ((n:ℝ)+1)^2 + D / ((n:ℝ)+1) ≤ D / (n:ℝ) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  field_simp
  linarith only [hD]

theorem tail_product {D : ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (h : ∀ n, ‖f n - 1‖ ≤ D / ((n:ℝ)+1)^2) {m J : ℕ} (hm : 0 < m) (hJ : m ≤ J)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(∏ n ∈ Finset.range J, f n) - z‖ ≤ ‖(∏ n ∈ Finset.range m, f n) - z‖ + D / m := by
  have aux : ‖(∏ n ∈ Finset.range J, f n) - z‖ + D / J ≤
      ‖(∏ n ∈ Finset.range m, f n) - z‖ + D / m := by
    induction J, hJ using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hs := product_step (x := ∏ j ∈ Finset.range n, f j) (s := 1) (hf n) hz
      rw [mul_one] at hs
      rw [Finset.prod_range_succ, Nat.cast_succ]
      refine (add_le_add hs le_rfl).trans ?_
      rw [add_assoc]
      refine le_trans (add_le_add le_rfl ?_) ih
      exact (add_le_add (h n) le_rfl).trans (upper_sum hD (hm.trans_le hn))
  exact (le_add_of_nonneg_right (div_nonneg hD (Nat.cast_nonneg J))).trans aux

#print axioms partial_tendsto
#print axioms partial_succ
#print axioms partial_phase_succ
#print axioms partial_product
#print axioms tail_product

end ADM.Gowdy.VolumeUV
