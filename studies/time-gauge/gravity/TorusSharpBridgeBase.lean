import TorusSharpRecover

/-! # A fixed resolution determined only by the meter and the units -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace Real
open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {a b k h : ℝ} {i : Fin 5} {A : Detector} {L : Op D} {ha : 0 < a}

/-- The first decoded radius which covers the entire tighter meter. -/
def resolution (a k : ℝ) : ℕ := ⌈(a/4)/(k/2)⌉₊

theorem resolution_le (a : ℝ) (hk : 0 < k) :
    a/4 ≤ k/2*(resolution a k:ℝ) := by
  rw [mul_comm]
  exact (div_le_iff₀ (half_pos hk)).mp (Nat.le_ceil _)

theorem resolution_lt (ha : 0 < a) (hk : 0 < k) :
    k/2*(resolution a k:ℝ) < a/4 + k/2 := by
  have h := mul_lt_mul_of_pos_left
    (Nat.ceil_lt_add_one (show 0 ≤ (a/4)/(k/2) by positivity)) (half_pos hk)
  rw [mul_add,mul_div_cancel₀ _ (half_pos hk).ne',mul_one] at h
  exact h

theorem clamp_compare {r s u v : ℝ} :
    |max (-r) (min r u) - max (-s) (min s v)| ≤ max |r-s| |u-v| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (abs_min_sub_min_le_max _ _ _ _))
  rw [neg_sub_neg,abs_sub_comm]
  exact le_max_left _ _

theorem decoded_clamp (ha : 0 < a) (hk : 0 < k) (t : ℝ) :
    |k/2 * (polynomials ha hk (resolution a k)).eval (smear (meter a k) t) -
      meter (a/2) k (t/2)| ≤ k := by
  let n := resolution a k
  let v := smear (meter a k) t
  have hv : v ∈ Icc (-(a/2)) (a/2) :=
    Ioo_subset_Icc_self ((meter_range ha hk) ▸ mem_range_self _)
  have hl : |(polynomials ha hk n).eval v - decode a k n v| ≤ 1 :=
    (polynomials_error ha hk n hv).le.trans
      (div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hp : |k/2*(polynomials ha hk n).eval v - k/2*decode a k n v| ≤ k/2 := by
    rw [← mul_sub,abs_mul,abs_of_pos (half_pos hk)]
    exact mul_le_of_le_one_right (half_pos hk).le hl
  have hq : |k/2*decode a k n v - meter (a/2) k (t/2)| ≤ k/2 := by
    dsimp only [v]
    rw [decode_exact ha hk (Nat.cast_nonneg n),meter_eq (half_pos ha),
      saturate,mul_max_of_nonneg _ _ (half_pos hk).le,mul_neg,
      mul_min_of_nonneg _ _ (half_pos hk).le,show a/2/2 = a/4 by ring,
      show k*(t/2) = k/2*t by ring]
    refine clamp_compare.trans (max_le ?_ ?_)
    · rw [abs_of_nonneg (sub_nonneg.mpr (resolution_le a hk))]
      exact (sub_le_iff_le_add'.mpr (resolution_lt ha hk).le)
    · rw [sub_self,abs_zero]; exact (half_pos hk).le
  exact (abs_sub_le _ (k/2*decode a k n v) _).trans
    ((add_le_add hp hq).trans_eq (add_halves k))

#print axioms resolution_le
#print axioms resolution_lt
#print axioms decoded_clamp
end ADM.Quantum.Sharp.Free
