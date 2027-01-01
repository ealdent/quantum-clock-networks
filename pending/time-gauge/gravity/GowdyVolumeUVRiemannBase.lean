import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Right endpoint sampling at inverse integer mesh size

Each interval is sampled at its right endpoint. A fixed block of length
`L` contains exactly `L*m` samples at mesh `1/m`. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVRiemann
open Filter Finset Set
open scoped Topology
set_option maxHeartbeats 600000

variable {f : ℝ → ℝ} {V : ℕ → ℕ → ℝ}

private theorem sum_error {L m : ℕ} (hm : 0 < m) {a b : ℕ → ℝ} {c : ℝ}
    (h : ∀ n < L*m, |a n - b n| ≤ c / m) :
    |(∑ n ∈ Finset.range (L*m), a n) - ∑ n ∈ Finset.range (L*m), b n| ≤ L*c := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ Finset.range (L*m), c/m :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      field_simp

theorem block_bound (hf : Continuous f) (L : ℕ) {m : ℕ} (hm : 0 < m) {c : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) L, ∀ y ∈ Icc (0:ℝ) L, dist x y ≤ 1 / m →
      dist (f x) (f y) ≤ c) :
    |(∑ n ∈ Finset.range (L*m), f (((n:ℝ)+1)/m)) / m -
      ∫ s in (0:ℝ)..(L:ℝ), f s| ≤ L*c := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let a (n : ℕ) := (n : ℝ)/m
  have ht : (∑ n ∈ Finset.range (L*m), ∫ s in a n..a (n+1), f s) =
      ∫ s in (0:ℝ)..(L:ℝ), f s := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun _ _ => hf.intervalIntegrable _ _)]
    simp only [a, Nat.cast_zero, zero_div, Nat.cast_mul, mul_div_cancel_right₀ _ hm'.ne']
  rw [← ht, Finset.sum_div]
  apply sum_error hm
  intro n hn
  have ha : 0 ≤ a n := by unfold a; positivity
  have hstep : a (n+1) - a n = 1/m := by
    unfold a
    rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left]
  have hab : a n ≤ a (n+1) := sub_nonneg.mp (hstep.symm ▸ (by positivity : (0:ℝ) ≤ 1 / m))
  have hb : a (n+1) ≤ L := by
    apply (div_le_iff₀ hm').mpr
    exact_mod_cast Nat.succ_le_of_lt hn
  have he : f (((n:ℝ)+1)/m) / m = ∫ _s in a n..a (n+1), f (a (n+1)) := by
    rw [intervalIntegral.integral_const, hstep, smul_eq_mul, one_div, mul_comm,
      ← div_eq_mul_inv]
    simp only [a, Nat.cast_add, Nat.cast_one]
  rw [he, ← intervalIntegral.integral_sub intervalIntegrable_const
    (hf.intervalIntegrable _ _), ← Real.norm_eq_abs]
  have hbound : ∀ x ∈ Set.uIoc (a n) (a (n+1)), ‖f (a (n+1)) - f x‖ ≤ c := by
    rw [Set.uIoc_of_le hab]
    intro x hx
    rw [← dist_eq_norm]
    refine h _ ⟨ha.trans hab, hb⟩ _ ⟨ha.trans hx.1.le, hx.2.trans hb⟩ ?_
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2), ← hstep]
    exact sub_le_sub_left hx.1.le _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq ?_
  rw [hstep, abs_of_pos (by positivity : (0:ℝ) < 1 / m), mul_one_div]

theorem block (hf : Continuous f) (L : ℕ) :
    Tendsto (fun m : ℕ => (∑ n ∈ Finset.range (L*m), f (((n:ℝ)+1)/m)) / m)
      atTop (𝓝 (∫ s in (0:ℝ)..(L:ℝ), f s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let c := ε / ((L:ℝ)+1)
  have hc : 0 < c := by unfold c; positivity
  have hsmall : (L:ℝ)*c < ε := by
    have he : ((L:ℝ)+1)*c = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Icc (0:ℝ) L))) c hc
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat 1).eventually_lt_const hδ] with m hm hmesh
  rw [Real.dist_eq]
  exact (block_bound hf L hm (fun x hx y hy hd =>
    (hu x hx y hy (hd.trans_lt hmesh)).le)).trans_lt hsmall

theorem perturbed_block (hf : Continuous f) (L : ℕ)
    (h : ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∀ n : ℕ, n < L*m →
      |V m n - f (((n:ℝ)+1)/m)| ≤ C / m) :
    Tendsto (fun m : ℕ => (∑ n ∈ Finset.range (L*m), V m n) / m)
      atTop (𝓝 (∫ s in (0:ℝ)..(L:ℝ), f s)) := by
  obtain ⟨C, hC⟩ := h
  have he : Tendsto (fun m : ℕ => ((∑ n ∈ Finset.range (L*m), V m n) / m -
      (∑ n ∈ Finset.range (L*m), f (((n:ℝ)+1)/m)) / m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (L*C))
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact div_le_div_of_nonneg_right (sum_error hm (hC m hm)) (Nat.cast_nonneg _)
  simpa only [sub_add_cancel, zero_add] using he.add (block hf L)

#print axioms block_bound
#print axioms block
#print axioms perturbed_block

end ADM.Gowdy.VolumeUVRiemann
