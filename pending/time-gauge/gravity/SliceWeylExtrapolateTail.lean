import SliceWeylExtrapolateTailBase

/-! # Arbitrary-order cancellation by an exact two-term recursion -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Reserve
open Finset Filter
open scoped Topology
set_option maxHeartbeats 500000

namespace Extrapolation

def scale (m i : ℕ) : ℝ := ((i+1:ℕ):ℝ) / (spacing m:ℝ)

def coefficient (m i j : ℕ) : ℝ :=
  2 * (weights m (spacing m) (i+1) : ℝ) * scale m i ^ j

/-- Exponent j counts inverse-scale factors. Exponent k counts remaining tilts. -/
def error (m j k R : ℕ) (p : ℝ) :=
  tilt R p ^ k - ∑ i ∈ range m,
    coefficient m i j * tilt (spacing m / (i+1) * R) p ^ k

theorem scale_exact {m i : ℕ} (hi : i ∈ range m) :
    scale m i * ((spacing m / (i+1) : ℕ):ℝ) = 1 := by
  have hq : (spacing m:ℝ) ≠ 0 := by exact_mod_cast (spacing_pos m).ne'
  rw [scale,mul_comm,← mul_div_assoc,← Nat.cast_mul,spacing_factor hi,div_self hq]

theorem sample_step {m i : ℕ} (hi : i ∈ range m) (j k R : ℕ) (p : ℝ) :
    let x := tilt (spacing m / (i+1) * R) p
    2 * (R:ℝ) * (coefficient m i j * x ^ (k+1)) =
      p^2 * (coefficient m i (j+1) * x ^ k) - coefficient m i (j+1) * x ^ (k+2) := by
  intro x
  have hs := tilt_step (spacing m / (i+1) * R) k p
  rw [Nat.cast_mul] at hs
  change 2 * (((spacing m/(i+1):ℕ):ℝ) * (R:ℝ)) * x ^ (k+1) =
    p^2 * x ^ k - x ^ (k+2) at hs
  rw [show coefficient m i (j+1) = coefficient m i j * scale m i by
    simp only [coefficient,pow_succ,mul_assoc]]
  linear_combination (coefficient m i j * scale m i) * hs -
    (2 * (R:ℝ) * coefficient m i j * x ^ (k+1)) * scale_exact hi

theorem error_step (m j k R : ℕ) (p : ℝ) :
    2 * (R:ℝ) * error m j (k+1) R p =
      p^2 * error m (j+1) k R p - error m (j+1) (k+2) R p := by
  unfold error
  rw [mul_sub,tilt_step,mul_sum,mul_sub,mul_sum]
  have he := sum_congr (s₁:=range m) (s₂:=range m) rfl
    (fun i hi => sample_step hi j k R p)
  rw [he,sum_sub_distrib]
  ring

theorem cancel {m j : ℕ} (hj : 1 ≤ j) (hm : j ≤ m) (R : ℕ) (p : ℝ) :
    error m j 0 R p = 0 := by
  simp only [error,pow_zero,mul_one,coefficient,scale,spacing_normalized m j hj hm,sub_self]

theorem initial (m j k : ℕ) (p : ℝ) :
    Tendsto (fun R => error m j (k+1) R p) atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℕ => ∑ i ∈ range m, coefficient m i j *
      tilt (spacing m/(i+1)*R) p ^ (k+1)) atTop (𝓝 0) := by
    have ht (i : ℕ) (hi : i ∈ range m) : Tendsto (fun R : ℕ => coefficient m i j *
        tilt (spacing m/(i+1)*R) p ^ (k+1)) atTop (𝓝 0) := by
      have he : Tendsto (fun R : ℕ => spacing m / (i+1) * R) atTop atTop :=
        tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R (spacing_factor_pos hi)) tendsto_id
      have h := (((tilt_limit p).comp he).pow (k+1)).const_mul (coefficient m i j)
      simpa only [Function.comp_def,zero_pow (Nat.succ_ne_zero k),mul_zero] using h
    simpa only [sum_const_zero] using tendsto_finset_sum (range m) ht
  have hh := ((tilt_limit p).pow (k+1)).sub hi
  simpa only [zero_pow (Nat.succ_ne_zero k),sub_zero,error] using hh

theorem limit (m : ℕ) (p : ℝ) (n j k : ℕ) (hn : j+n ≤ m) (hk : 1 ≤ j+k) :
    Tendsto (fun R : ℕ => (R:ℝ)^n * error m j k R p) atTop (𝓝 0) := by
  induction n generalizing j k with
  | zero =>
    cases k with
    | zero =>
      simp only [cancel (show 1 ≤ j by omega) (show j ≤ m by omega),mul_zero]
      exact tendsto_const_nhds
    | succ k => simpa only [pow_zero,one_mul] using initial m j k p
  | succ n ih =>
    cases k with
    | zero =>
      simp only [cancel (show 1 ≤ j by omega) (show j ≤ m by omega),mul_zero]
      exact tendsto_const_nhds
    | succ k =>
      have ha := ih (j+1) k (by omega) (by omega)
      have hb := ih (j+1) (k+2) (by omega) (by omega)
      have ht := ((ha.const_mul (p^2)).sub hb).div_const 2
      rw [mul_zero,sub_zero,zero_div] at ht
      refine ht.congr fun R => ?_
      rw [pow_succ]
      linear_combination -((R:ℝ)^n/2) * error_step m j k R p

end Extrapolation

theorem remnant_limit (m : ℕ) (p : ℝ) :
    Tendsto (fun R : ℕ => (R:ℝ)^m * remnant m R p) atTop (𝓝 0) := by
  simpa only [remnant,Extrapolation.error,Extrapolation.coefficient,pow_one,pow_zero,mul_one]
    using Extrapolation.limit m p m 0 1 (by omega) (by omega)

#print axioms Extrapolation.error_step
#print axioms Extrapolation.limit
#print axioms remnant_limit
end ADM.Slice.Tidal.Fock.Reserve
