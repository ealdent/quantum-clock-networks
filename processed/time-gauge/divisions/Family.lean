import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- The labels of the divisions and how many real numbers they take.
   Block `e` has `r e` squared Schmidt coefficients. A label lists them
   for every block, from the largest down, nonnegative, all adding to
   one. The labels fill a set whose affine span has dimension
   `(∑ e, r e) - 1`, which is `(B - 1) + ∑ e, (r e - 1)` for `B` blocks
   that are not empty. -/
namespace Family

variable {ι : Type*} [Fintype ι]

/-- The labels: for every block its squared Schmidt coefficients from
    the largest down, nonnegative, all adding to one. -/
def Labels (r : ι → ℕ) : Set (∀ e, Fin (r e) → ℝ) :=
  {s | (∀ e, Antitone (s e)) ∧ (∀ e k, 0 ≤ s e k) ∧ ∑ e, ∑ k, s e k = 1}

/-- The sum of all the coefficients, as a linear function. -/
def total (r : ι → ℕ) : (∀ e, Fin (r e) → ℝ) →ₗ[ℝ] ℝ where
  toFun s := ∑ e, ∑ k, s e k
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]

/-- The sum of the numbers `r e - k` over all blocks and places. -/
noncomputable def norm (r : ι → ℕ) : ℝ := ∑ e, ∑ k : Fin (r e), ((r e : ℝ) - (k : ℕ))

/-- A label with every coefficient positive and every step down strict. -/
noncomputable def base (r : ι → ℕ) : ∀ e, Fin (r e) → ℝ :=
  fun e k => ((r e : ℝ) - (k : ℕ)) * (norm r)⁻¹

omit [Fintype ι] in
theorem gap (r : ι → ℕ) (e : ι) (k : Fin (r e)) : (1 : ℝ) ≤ (r e : ℝ) - (k : ℕ) := by
  have : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (r e : ℝ) := by exact_mod_cast k.2
  push_cast at this
  linarith

theorem norm_pos (r : ι → ℕ) (h : ∃ e, 0 < r e) : 0 < norm r := by
  obtain ⟨e₀, h₀⟩ := h
  refine Finset.sum_pos' (fun e _ => Finset.sum_nonneg fun k _ => by linarith [gap r e k])
    ⟨e₀, Finset.mem_univ _, ?_⟩
  haveI : Nonempty (Fin (r e₀)) := ⟨⟨0, h₀⟩⟩
  exact Finset.sum_pos (fun k _ => by linarith [gap r e₀ k]) Finset.univ_nonempty

theorem base_mem (r : ι → ℕ) (h : ∃ e, 0 < r e) : base r ∈ Labels r := by
  have T := norm_pos r h
  refine ⟨fun e k l hkl => ?_, fun e k => ?_, ?_⟩
  · have : ((k : ℕ) : ℝ) ≤ ((l : ℕ) : ℝ) := by exact_mod_cast hkl
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr T).le
  · exact mul_nonneg (by linarith [gap r e k]) (inv_pos.mpr T).le
  · show ∑ e, ∑ k : Fin (r e), ((r e : ℝ) - (k : ℕ)) * (norm r)⁻¹ = 1
    simp_rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ T.ne'

/-- Differences of labels add to zero. -/
theorem span_le (r : ι → ℕ) : vectorSpan ℝ (Labels r) ≤ LinearMap.ker (total r) := by
  rw [vectorSpan_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have ha' : total r a = 1 := ha.2.2
  have hb' : total r b = 1 := hb.2.2
  simp only [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub, ha', hb', sub_self]

/-- Every direction that adds to zero is a difference of labels, up to
    scale: from the label `base` one can move a little in any such
    direction and stay among the labels. -/
theorem ker_le (r : ι → ℕ) (h : ∃ e, 0 < r e) :
    LinearMap.ker (total r) ≤ vectorSpan ℝ (Labels r) := by
  intro v hv
  have hv0 : ∑ e, ∑ k, v e k = 0 := hv
  have T := norm_pos r h
  have cpos : 0 < (norm r)⁻¹ := inv_pos.mpr T
  set c : ℝ := (norm r)⁻¹ with hc
  set M : ℝ := ∑ e, ∑ k, |v e k| with hM
  have bound : ∀ e k, |v e k| ≤ M := fun e k =>
    (Finset.single_le_sum (f := fun k => |v e k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun e => ∑ k, |v e k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ e))
  have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set ε : ℝ := c / (2 * M + 1) with hε
  have εpos : 0 < ε := div_pos cpos (by linarith)
  have εM : ε * (2 * M) ≤ c := by
    have e : ε * (2 * M + 1) = c := by
      rw [hε]
      field_simp
    nlinarith
  let q : ∀ e, Fin (r e) → ℝ := fun e k => ((r e : ℝ) - (k : ℕ)) * c + ε * v e k
  have hq : q ∈ Labels r := by
    refine ⟨fun e k l hkl => ?_, fun e k => ?_, ?_⟩
    · show ((r e : ℝ) - (l : ℕ)) * c + ε * v e l ≤ ((r e : ℝ) - (k : ℕ)) * c + ε * v e k
      rcases eq_or_lt_of_le hkl with rfl | hlt
      · exact le_rfl
      · have step : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ ((l : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at step
        have b1 := abs_le.mp (bound e k)
        have b2 := abs_le.mp (bound e l)
        have d : ε * (v e l - v e k) ≤ ε * (2 * M) :=
          mul_le_mul_of_nonneg_left (by linarith) εpos.le
        nlinarith
    · show 0 ≤ ((r e : ℝ) - (k : ℕ)) * c + ε * v e k
      have b1 := abs_le.mp (bound e k)
      have d : ε * (-M) ≤ ε * v e k := mul_le_mul_of_nonneg_left (by linarith) εpos.le
      have g := gap r e k
      nlinarith
    · show ∑ e, ∑ k : Fin (r e), (((r e : ℝ) - (k : ℕ)) * c + ε * v e k) = 1
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hv0, mul_zero, add_zero]
      exact mul_inv_cancel₀ T.ne'
  have d : q -ᵥ base r ∈ vectorSpan ℝ (Labels r) := vsub_mem_vectorSpan ℝ hq (base_mem r h)
  have e : v = ε⁻¹ • (q -ᵥ base r) := by
    funext e k
    simp only [q, base, vsub_eq_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← hc]
    field_simp
    ring
  rw [e]
  exact Submodule.smul_mem _ _ d

/-- **The labels take `(∑ e, r e) - 1` real numbers.** This is the
    dimension of the smallest flat set that contains them. -/
theorem dimension (r : ι → ℕ) :
    Module.finrank ℝ (vectorSpan ℝ (Labels r)) = (∑ e, r e) - 1 := by
  by_cases h : ∃ e, 0 < r e
  · rw [le_antisymm (span_le r) (ker_le r h)]
    have onto : LinearMap.range (total r) = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun y => ⟨y • base r, ?_⟩
      have one : total r (base r) = 1 := (base_mem r h).2.2
      rw [map_smul, one, smul_eq_mul, mul_one]
    have sum := LinearMap.finrank_range_add_finrank_ker (total r)
    rw [onto, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at sum
    simp only [Module.finrank_fin_fun] at sum
    omega
  · have zero : ∀ e, r e = 0 := fun e => Nat.eq_zero_of_not_pos fun p => h ⟨e, p⟩
    have none : Labels r = ∅ := by
      ext s
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, hs⟩
      have z : ∑ e, ∑ k : Fin (r e), s e k = 0 := Finset.sum_eq_zero fun e _ => by
        haveI : IsEmpty (Fin (r e)) := by
          rw [zero e]
          infer_instance
        exact Finset.sum_of_isEmpty _
      linarith
    rw [none, vectorSpan_empty, finrank_bot]
    simp [zero]

/-- The same number, counted by blocks. -/
theorem count (r : ι → ℕ) :
    (∑ e, r e) - 1 = (Fintype.card {e // 0 < r e} - 1) + ∑ e, (r e - 1) := by
  have key : ∑ e, r e = Fintype.card {e // 0 < r e} + ∑ e, (r e - 1) := by
    rw [Fintype.card_subtype, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> omega
  by_cases h : ∃ e, 0 < r e
  · obtain ⟨e, he⟩ := h
    have some : 0 < Fintype.card {e // 0 < r e} := Fintype.card_pos_iff.mpr ⟨⟨e, he⟩⟩
    omega
  · have zero : ∀ e, r e = 0 := fun e => Nat.eq_zero_of_not_pos fun p => h ⟨e, p⟩
    simp [zero]

/-- **The count.** With `B` blocks that are not empty and `r e` Schmidt
    coefficients in block `e`, the labels take
    `(B - 1) + ∑ e, (r e - 1)` real numbers. -/
theorem counted (r : ι → ℕ) :
    Module.finrank ℝ (vectorSpan ℝ (Labels r))
      = (Fintype.card {e // 0 < r e} - 1) + ∑ e, (r e - 1) :=
  (dimension r).trans (count r)

/-- Two blocks that are not empty leave at least one free number. -/
theorem at_least_one (r : ι → ℕ) (h : 2 ≤ Fintype.card {e // 0 < r e}) :
    1 ≤ (Fintype.card {e // 0 < r e} - 1) + ∑ e, (r e - 1) := by
  omega

/-- Two blocks of one level each: one free number, the angle of the
    example with two levels for clock and rest. -/
theorem two_levels :
    Module.finrank ℝ (vectorSpan ℝ (Labels fun _ : Fin 2 => 1)) = 1 := by
  rw [dimension]
  simp

#print axioms gap
#print axioms norm_pos
#print axioms base_mem
#print axioms span_le
#print axioms ker_le
#print axioms dimension
#print axioms count
#print axioms counted
#print axioms at_least_one
#print axioms two_levels
end Family
