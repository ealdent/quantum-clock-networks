import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
/- A lower triangle of response functionals requires equally many
   independent detector contrasts. All sizes are real linear dimensions. -/
namespace ReaderCost
open Finset
variable {I W : Type} [Fintype I] [AddCommGroup W] [Module ℝ W]

theorem independent (a : I → W) (f : I → W →ₗ[ℝ] ℝ) (size : I → ℕ)
    (hit : ∀ i, f i (a i) ≠ 0)
    (off : ∀ i j, j ≠ i → size i ≤ size j → f i (a j) = 0) :
    LinearIndependent ℝ a := by
  classical
  apply Fintype.linearIndependent_iff.2
  intro c eq k
  by_contra h
  let S := univ.filter fun i => c i ≠ 0
  obtain ⟨i, hi, low⟩ := exists_min_image S size ⟨k, mem_filter.mpr ⟨mem_univ k,h⟩⟩
  have ci := (mem_filter.mp hi).2
  have zero : ∑ j, c j * f i (a j) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg (f i) eq
  rw [sum_eq_single i] at zero
  · exact (mul_ne_zero ci (hit i)) zero
  · intro j hj ne
    by_cases z : c j = 0
    · simp [z]
    · rw [off i j ne (low j (mem_filter.mpr ⟨hj, z⟩)), mul_zero]
  · simp

theorem lower [Module.Finite ℝ W] (a : I → W) (f : I → W →ₗ[ℝ] ℝ) (size : I → ℕ)
    (hit : ∀ i, f i (a i) ≠ 0)
    (off : ∀ i j, j ≠ i → size i ≤ size j → f i (a j) = 0) :
    Fintype.card I ≤ Module.finrank ℝ W :=
  (independent a f size hit off).fintype_card_le_finrank

/-- Any family realizing every singleton source / minimal target pattern
    must have at least that many real control dimensions. -/
theorem groups {V : Type} [Module.Finite ℝ W]
    (a : I → W) (f : I → W →ₗ[ℝ] ℝ) (src : I → V) (targets : I → Finset V)
    (distinct : ∀ i j, src i = src j → targets i = targets j → i = j)
    (hit : ∀ i, f i (a i) ≠ 0)
    (pattern : ∀ i j, f i (a j) ≠ 0 → src j = src i ∧ targets j ⊆ targets i) :
    Fintype.card I ≤ Module.finrank ℝ W := by
  apply lower a f (fun i => (targets i).card) hit
  intro i j ne sz
  by_contra h
  have p := pattern i j h
  exact ne (distinct j i p.1 (eq_of_subset_of_card_le p.2 sz))

/-- The common order problem. A forbidden group effect is given a linear
    witness in the physical contrast. The "new" inequality in each row
    may be entirely collective, with no detectable singleton response. -/
theorem ordered [Module.Finite ℝ W] {k : ℕ}
    (a : Fin (k+1) → W) (f : Fin (k+1) → W →ₗ[ℝ] ℝ)
    (hit : ∀ i, f i (a i) ≠ 0) (old : ∀ i j, j < i → f i (a j) = 0) :
    k + 1 ≤ Module.finrank ℝ W := by
  have h := lower a f (fun i => k - i.val) hit (by
    intro i j ne sz
    apply old i j
    dsimp at sz
    omega)
  simpa using h

#print axioms lower
#print axioms groups
#print axioms ordered
end ReaderCost

/- Ranks of the prefix insertion sweep. Slots and site names start at 0.
   Parameter j counts how many crossings in round i are completed. -/
namespace Sweep
def rank (i j v : ℕ) : ℕ :=
  if v < i then (if v < j then i-v else i-1-v)
  else if v = i then i-j else v

theorem inject {i j : ℕ} (h : j ≤ i) : Function.Injective (rank i j) := by
  intro x y
  simp only [rank]
  split_ifs <;> omega

theorem changed {i j : ℕ} (h : j < i) :
    rank i j j < rank i j i ∧ rank i (j+1) i < rank i (j+1) j := by
  simp [rank,h]; omega

theorem crossing {i j x y : ℕ} (h : j < i) (pre : rank i j y ≤ rank i j x)
    (post : rank i (j+1) x < rank i (j+1) y) : x = i ∧ y = j := by
  by_cases hx : x = i
  · subst x
    simp only [rank] at pre post
    split_ifs at * <;> omega
  · have dec : rank i j x ≤ rank i (j+1) x := by
      simp only [rank]; split_ifs <;> omega
    have hy : y = j := by
      by_contra ne
      have dec' : rank i (j+1) y ≤ rank i j y := by
        simp only [rank]; split_ifs <;> omega
      omega
    subst y
    simp only [rank] at pre post
    split_ifs at * <;> omega

/-- Every target disallowed just before this crossing was also
    disallowed at every earlier stage for this source. -/
theorem previous {i j a b v : ℕ} (h : j < i) (s : b ≤ a)
    (early : a < i ∨ (a = i ∧ b ≤ j)) (pre : rank i j v ≤ rank i j i) :
    rank a b v ≤ rank a b i := by
  simp only [rank] at pre ⊢
  split_ifs at * <;> omega

/-- A changed group is fresh even if it has no singleton effect. -/
theorem fresh {i j a b x : ℕ} {S : Set ℕ} (h : j < i) (s : b ≤ a)
    (early : a < i ∨ (a = i ∧ b ≤ j)) (pre : ¬ ∃ v ∈ S, rank i j x < rank i j v)
    (post : ∃ v ∈ S, rank i (j+1) x < rank i (j+1) v) :
    ¬ ∃ v ∈ S, rank a b x < rank a b v := by
  have no : ∀ v ∈ S, rank i j v ≤ rank i j x := fun v hv =>
    Nat.le_of_not_lt (fun lt => pre ⟨v,hv,lt⟩)
  obtain ⟨w, hw, lt⟩ := post
  obtain ⟨rfl,_⟩ := crossing h (no w hw) lt
  rintro ⟨v,hv,lt'⟩
  exact (Nat.not_lt_of_ge (previous h s early (no v hv))) lt'
#print axioms inject
#print axioms changed
#print axioms fresh
end Sweep

namespace PhaseReader
/-- Coordinates of the constructive decoder. Each directed pair uses
    the sum or difference of the same two contrast coordinates. -/
def weight (h : ℝ) (a b : ℕ) (r : ℕ → ℕ) : ℝ :=
  h * (1 + (if r a < r b then (1:ℝ) else -1))

theorem select (h : ℝ) (hp : 0 < h) (a b : ℕ) (r : ℕ → ℕ) :
    weight h a b r ≠ 0 ↔ r a < r b := by
  unfold weight
  split_ifs with v
  · exact iff_of_true (by linarith) v
  · exact iff_of_false (by simp) v

/-- Every constraint met by the selected order is recorded via pairs.
    All other compatible ranks induce the same comparisons. -/
theorem exact_order {n : ℕ} (h : ℝ) (hp : 0 < h) (r : ℕ → ℕ) :
    ∀ s : ℕ → ℕ, (∀ a < n, ∀ b < n, weight h a b r ≠ 0 → s a < s b) ↔
      ∀ a < n, ∀ b < n, r a < r b → s a < s b := by
  intro s
  simp only [select h hp]

/-- Complementary sign coordinates distinguish the two directions. -/
theorem paired (h : ℝ) {a b : ℕ} {r : ℕ → ℕ} (ne : r a ≠ r b) :
    weight h a b r + weight h b a r = 2*h := by
  rcases lt_or_gt_of_ne ne with h1 | h1
  · simp only [weight, if_pos h1, if_neg (not_lt_of_ge h1.le)]; ring
  · simp only [weight, if_pos h1, if_neg (not_lt_of_ge h1.le)]; ring
#print axioms exact_order
#print axioms paired
end PhaseReader
