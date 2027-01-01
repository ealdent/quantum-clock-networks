import GowdyBeamSupport

/-! # Exact quantum lower bound after removing the spectral floor -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum Operator.Spectrum.Occupation
open scoped Classical
variable {B : Prescription} {a b : ℝ}

def excitation (B : Prescription) (z : Balanced) (i : ℕ) :=
  2 * frequency (B.F i) * Circular.count (z.val i) / circumference

theorem band_excess (H : Strict B) (S : Set ℕ) (z : Balanced) :
    value B S z - value B S empty =
      ∑ i ∈ z.val.support with i ∈ S, excitation B z i := by
  have e : bandSum B S z.val - bandSum B S empty.val =
      ∑ i ∈ z.val.support, if i ∈ S then
        2*frequency (B.F i)*Circular.count (z.val i) else (0:ℝ) := by
    apply ((band_hasSum H S z.val).sub (band_hasSum H S empty.val)).unique
    have ht (i : ℕ) (hi : i ∉ z.val.support) :
        (if i ∈ S then 2*frequency (B.F i)*Circular.count (z.val i) else (0:ℝ)) = 0 := by
      simp [Finsupp.notMem_support_iff.mp hi,Circular.count]
    refine (hasSum_sum_of_ne_finset_zero (s:=z.val.support) ht).congr_fun fun i => ?_
    by_cases hi : i ∈ S <;> simp [hi,perMode,Circular.energy,empty,Circular.count]
  rw [value,value,← sub_div,e,← Finset.sum_filter,Finset.sum_div]
  rfl

theorem site_minimum (ha : 0 < a) (hb : 0 < b) (hab : a < b) (z : Balanced) (i : ℕ) :
    (b-a)*|signed i z| ≤ excitation (accumulated zero_lt_one ha hb) z i := by
  have hc := circumference_pos
  have hk := freq_pos i
  have he : |chargeAt i z| ≤ (Circular.count (z.val i):ℝ) := by
    simp only [chargeAt,Circular.charge,Circular.count,Nat.cast_add,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (z.val i).1,Nat.cast_nonneg (α:=ℝ) (z.val i).2]
  rw [signed,abs_div,abs_mul,abs_neg,abs_of_pos hc,abs_of_pos hk,← mul_div_assoc,
    excitation,div_le_div_iff_of_pos_right hc,← mul_assoc]
  apply mul_le_mul _ he (abs_nonneg _)
  · have hp := (strict zero_lt_one ha hb hab).pos_freq i
    exact (mul_pos (by norm_num : (0:ℝ) < 2) hp).le
  · change (b-a)*freq i ≤ 2 * frequency (integrated (freq i) 1 a b)
    linarith [integrated_frequency hk zero_lt_one ha hab]

def signedSum (S : Set ℕ) (z : Balanced) :=
  ∑ i ∈ z.val.support with i ∈ S, signed i z

theorem band_minimum (ha : 0 < a) (hb : 0 < b) (hab : a < b) (S : Set ℕ)
    (z : Balanced) :
    (b-a)*|signedSum S z| ≤
      value (accumulated zero_lt_one ha hb) S z -
      value (accumulated zero_lt_one ha hb) S empty := by
  rw [signedSum,band_excess (strict zero_lt_one ha hb hab)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (sub_nonneg.mpr hab.le)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => site_minimum ha hb hab z i

theorem tail_momentum (z : Balanced) :
    signedSum (Set.Ioi 0) z = -signed 0 z := by
  unfold signedSum
  have h (S : Set ℕ) (hS : S = Set.Ioi 0) :
      z.val.support.filter (fun i => i ∈ S) = z.val.support.erase 0 := by
    subst S
    ext i
    simp only [Finset.mem_filter,Set.mem_Ioi,Finset.mem_erase]
    rw [Nat.pos_iff_ne_zero,and_comm]
  rw [h _ rfl]
  by_cases hi : 0 ∈ z.val.support
  · have he := Finset.sum_erase_add _ (fun i => signed i z) hi
    rw [total_zero z] at he
    exact eq_neg_of_add_eq_zero_left he
  rw [outside z 0 hi,Finset.erase_eq_of_notMem hi,total_zero,neg_zero]

/-- This inequality holds on every balanced joint outcome, independently of
    any coherent-state or small-h assumption. -/
theorem tail_minimum (ha : 0 < a) (hb : 0 < b) (hab : a < b) (z : Balanced) :
    (b-a)*|signed 0 z| ≤
      value (accumulated zero_lt_one ha hb) (Set.Ioi 0) z -
      value (accumulated zero_lt_one ha hb) (Set.Ioi 0) empty := by
  have he := band_minimum ha hb hab (Set.Ioi 0) z
  rw [tail_momentum z,abs_neg] at he
  exact he

#print axioms band_excess
#print axioms tail_minimum

end ADM.Gowdy.Beam
