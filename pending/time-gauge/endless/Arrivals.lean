import Regardless
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Exact

/- How many waves may enter. The condition is that the volumes at which the waves enter
   have a finite sum of 1/volume. -/
namespace Arrivals
open Filter Topology

theorem inv_low (j : ℕ) : Real.log (j + 2) - Real.log (j + 1) ≤ 1 / ((j : ℝ) + 1) := by
  have a : (0 : ℝ) < j + 1 := by positivity
  rw [← Real.log_div (by positivity) a.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

theorem inv_high (j : ℕ) : 1 / ((j : ℝ) + 2) ≤ Real.log (j + 2) - Real.log (j + 1) := by
  have a : (0 : ℝ) < j + 1 := by positivity
  have b : (0 : ℝ) < j + 2 := by positivity
  have l := Real.log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne'] at l
  have : ((j : ℝ) + 1) / (j + 2) - 1 = -(1 / (j + 2)) := by field_simp; ring
  linarith

/-- **A fixed shortest wavelength.** Then the number of waves is proportional to the volume, and wave j enters at the
    volume v (j + 1). The sum of 1/volume over the first N waves grows as slowly as the logarithm of N, but it grows. -/
theorem fixed {v : ℝ} (v0 : 0 < v) (N : ℕ) : Real.log (N + 1) / v ≤ ∑ j ∈ Finset.range N, (v * ((j : ℝ) + 1))⁻¹ ∧ ∑ j ∈ Finset.range (N + 1), (v * ((j : ℝ) + 1))⁻¹ ≤ (1 + Real.log (N + 1)) / v := by
  have e : ∀ n, ∑ j ∈ Finset.range n, (v * ((j : ℝ) + 1))⁻¹ = (∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1)) / v := fun n => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [e, e]
  constructor
  · refine div_le_div_of_nonneg_right ?_ v0.le
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := inv_low n
      push_cast at ih ⊢
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      linarith
  · refine div_le_div_of_nonneg_right ?_ v0.le
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := inv_high n
      push_cast at ih ⊢
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      linarith

theorem fixed_not {v : ℝ} (v0 : 0 < v) : ¬ Summable fun j : ℕ => (v * ((j : ℝ) + 1))⁻¹ := fun h => by
  have b : ∀ N : ℕ, Real.log (N + 1) ≤ v * ∑' j : ℕ, (v * ((j : ℝ) + 1))⁻¹ := fun N => by
    have := (fixed v0 N).1.trans (h.sum_le_tsum _ fun j _ => by positivity)
    rwa [div_le_iff₀ v0, mul_comm] at this
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (v * ∑' j : ℕ, (v * ((j : ℝ) + 1))⁻¹))
  have := (Real.lt_log_iff_exp_lt (by positivity)).mpr (hN.trans (lt_add_one (N : ℝ)))
  linarith [b N]

/-- One step of the sum of the powers j^(-1-ε). -/
theorem step {ε : ℝ} (ε0 : 0 < ε) (j : ℕ) : ((j : ℝ) + 2) ^ (-(1 + ε)) ≤ 1 / ε * ((j : ℝ) + 1) ^ (-ε) - 1 / ε * ((j : ℝ) + 2) ^ (-ε) := by
  have pos : ∀ s : ℝ, s ∈ Set.Icc ((j : ℝ) + 1) (j + 2) → 0 < s := fun s hs => by have := hs.1; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  have c : ∀ s : ℝ, 0 < s → HasDerivAt (fun s : ℝ => -(1 / ε * s ^ (-ε))) (s ^ (-(1 + ε))) s := fun s s0 => by
    refine ((Exact.power (-ε) s0).const_mul (1 / ε)).neg.congr_deriv ?_
    rw [show -ε - 1 = -(1 + ε) by ring]; field_simp
  have k := Regardless.slide (f := fun s : ℝ => ((j : ℝ) + 2) ^ (-(1 + ε)) * s) (f' := fun _ => ((j : ℝ) + 2) ^ (-(1 + ε))) (G := fun s => -(1 / ε * s ^ (-ε))) (G' := fun s => s ^ (-(1 + ε)))
    (a := (j : ℝ) + 1) (b := j + 2) (by linarith) (by fun_prop) (fun s hs => (c s (pos s hs)).continuousAt.continuousWithinAt) (fun s _ => by simpa using (hasDerivAt_id s).const_mul (((j : ℝ) + 2) ^ (-(1 + ε))))
    (fun s hs => c s (pos s (Set.Ioo_subset_Icc_self hs))) fun s hs => by
      have p := pos s (Set.Ioo_subset_Icc_self hs)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow_of_nonpos p hs.2.le (by linarith)
  have l := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using k)
  linarith

/-- **A shortest wavelength that grows, however slowly.** If wave j enters at the volume v (j + 1)^(1+ε) or later, all sums of
    1/volume stay below (1 + 1/ε)/v. -/
theorem slowly {ε v : ℝ} (ε0 : 0 < ε) (v0 : 0 < v) {V : ℕ → ℝ} (hV : ∀ j : ℕ, v * ((j : ℝ) + 1) ^ (1 + ε) ≤ V j) :
    Summable (fun j => (V j)⁻¹) ∧ ∑' j, (V j)⁻¹ ≤ (1 + 1 / ε) / v := by
  have p : ∀ j : ℕ, 0 < v * ((j : ℝ) + 1) ^ (1 + ε) := fun j => mul_pos v0 (Real.rpow_pos_of_pos (by positivity) _)
  have t : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-(1 + ε)) ≤ 1 + 1 / ε - 1 / ε * ((N : ℝ) + 1) ^ (-ε) := fun N => by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := step ε0 n
      push_cast at ih ⊢
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      linarith
  have b : ∀ N, ∑ j ∈ Finset.range N, (V j)⁻¹ ≤ (1 + 1 / ε) / v := fun N => by
    calc ∑ j ∈ Finset.range N, (V j)⁻¹ ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ (-(1 + ε)) / v := Finset.sum_le_sum fun j _ => by
          refine (inv_anti₀ (p j) (hV j)).trans (le_of_eq ?_)
          rw [Real.rpow_neg (by positivity)]; field_simp
      _ ≤ ∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-(1 + ε)) / v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ) fun j _ _ => by positivity
      _ = (∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-(1 + ε))) / v := (Finset.sum_div _ _ _).symm
      _ ≤ _ := by
        refine div_le_div_of_nonneg_right ((t N).trans ?_) v0.le
        have : 0 ≤ 1 / ε * ((N : ℝ) + 1) ^ (-ε) := by positivity
        linarith
  have n : ∀ j, 0 ≤ (V j)⁻¹ := fun j => inv_nonneg.mpr ((p j).le.trans (hV j))
  have s := summable_of_sum_range_le n b
  exact ⟨s, s.tsum_le_of_sum_range_le b⟩

#print axioms fixed
#print axioms fixed_not
#print axioms slowly
end Arrivals
