import SplitFlatDegreeEval

/-! # Continuous extension of the divided polynomial along a moving direction -/
noncomputable section
namespace ADM.Split.Taub
open Finset Filter Repeat
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 620000
set_option maxRecDepth 2600

variable {ι : Type} {P : Block ι} {z v : ι → ℝ}

private theorem mono_continuous (l : List ι) : Continuous (fun x : ι → ℝ => mono x l) := by
  induction l with
  | nil => simp [mono, continuous_const]
  | cons a l ih =>
    simp only [mono_cons]
    exact (continuous_apply a).mul ih

theorem eval_continuous (P : Block ι) : Continuous P.eval := by
  unfold Block.eval
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (mono_continuous (P.w i))

private def extent (P : Block ι) : ℕ := P.terms.sup fun i => (P.w i).length

/-- The polynomial left after deleting all degrees below m and dividing
the remaining terms by the m-th power of the line parameter. -/
def remainder (P : Block ι) (z : ι → ℝ) (m : ℕ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ k ∈ range (extent P + 1), t^k * (FlatPair.degree z (m+k) P).eval x

theorem remainder_zero (P : Block ι) (z : ι → ℝ) (m : ℕ) (x : ι → ℝ) :
    remainder P z m 0 x = (FlatPair.degree z m P).eval x := by
  rw [remainder, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero, one_mul, Nat.add_zero]
  intro k _ hk
  rw [zero_pow hk, zero_mul]

theorem remainder_continuous (P : Block ι) (z : ι → ℝ) (m : ℕ) :
    Continuous (fun p : ℝ × (ι → ℝ) => remainder P z m p.1 p.2) := by
  unfold remainder
  exact continuous_finset_sum _ fun k _ =>
    (continuous_fst.pow k).mul ((eval_continuous _).comp continuous_snd)

theorem factor {m : ℕ} (hm : ∀ i < m, ∀ x, (FlatPair.degree z i P).eval x = 0)
    (t : ℝ) (x : ι → ℝ) :
    P.eval (line z x t) = t^m * remainder P z m t x := by
  have hd : P.On (fun l => l.length ≤ m + extent P) := by
    intro i hi _
    exact (Finset.le_sup (f := fun j => (P.w j).length) hi).trans (Nat.le_add_left _ _)
  unfold line
  rw [FlatPair.degree_eval hd, Nat.add_assoc, Finset.sum_range_add,
    sum_eq_zero (fun i hi => by rw [hm i (mem_range.mp hi) x, mul_zero]),
    zero_add, remainder, Finset.mul_sum]
  exact sum_congr rfl fun k _ => by rw [pow_add, mul_assoc]

/-- An arbitrary refining family of nonzero parameters and directions.
Convergence of the directions is pointwise in the polynomial variables. -/
theorem degree_limit {m : ℕ} (hm : ∀ i < m, ∀ x, (FlatPair.degree z i P).eval x = 0)
    {τ : Type*} {l : Filter τ} {t : τ → ℝ} {u : τ → ι → ℝ}
    (ht : Tendsto t l (𝓝[≠] 0)) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => P.eval (line z (u i) (t i)) / (t i)^m) l
      (𝓝 ((FlatPair.degree z m P).eval v)) := by
  obtain ⟨ht₀, ht'⟩ := tendsto_nhdsWithin_iff.mp ht
  have h := ((remainder_continuous P z m).tendsto (0, v)).comp (ht₀.prodMk_nhds hu)
  rw [← remainder_zero P z m v]
  refine h.congr' ?_
  filter_upwards [ht'] with i hi
  change remainder P z m (t i) (u i) = _
  rw [factor hm, mul_div_cancel_left₀ _ (pow_ne_zero m (show t i ≠ 0 from hi))]

theorem stationary (h₀ : P.eval z = 0) (h₁ : ∀ x, (traced x P).eval z = 0) :
    ∀ i < 2, ∀ x, (FlatPair.degree z i P).eval x = 0 := by
  intro i hi x
  interval_cases i
  · exact (FlatPair.degree_zero_eval z P x).trans h₀
  exact (FlatPair.degree_one_eval z P x).trans (h₁ x)

#print axioms eval_continuous
#print axioms remainder
#print axioms remainder_zero
#print axioms remainder_continuous
#print axioms factor
#print axioms degree_limit
#print axioms stationary

end ADM.Split.Taub
