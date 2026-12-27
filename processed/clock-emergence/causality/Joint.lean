import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Simultaneous model: each site has an unordered subset of cells.
   A response exists from i to j when some cell belongs to j but not i.
   The problem gives no ranking and does not require any to exist. -/
namespace StaticCells
open Finset
variable {I K : Type} [DecidableEq K] (b : I → Finset K)

def gain (i j : I) := (b j \ b i).card
def gap (i j : I) := gain b i j + gain b j i
def passes (r : I → ℕ) := ∀ i j, 0 < gain b i j → r i < r j
def nested := ∀ i j, b i ⊆ b j ∨ b j ⊆ b i

theorem zero {i j : I} : gain b i j = 0 ↔ b j ⊆ b i := by
  simp [gain, sdiff_eq_empty_iff_subset]

theorem one_way {i j : I} (h : b i ⊆ b j) (g : 0 < gain b i j) :
    (b i).card < (b j).card := by
  by_contra! a
  have eq := eq_of_subset_of_card_le h a
  have z : gain b i j = 0 := (zero b).mpr (by rw [eq])
  omega

theorem legal_size (h : nested b) : passes b (fun i => (b i).card) := by
  intro i j g
  rcases h i j with f | f
  · exact one_way b f g
  · have := (zero b).mpr f
    omega

theorem existence : (∃ r, passes b r) ↔ nested b := by
  constructor
  · rintro ⟨r,h⟩ i j
    by_contra! ne
    have p := h i j (Nat.pos_of_ne_zero (mt (zero b).mp ne.2))
    have q := h j i (Nat.pos_of_ne_zero (mt (zero b).mp ne.1))
    omega
  · exact fun h => ⟨_,legal_size b h⟩

theorem forced {r : I → ℕ} (hr : passes b r) (distinct : Function.Injective b)
    (i j : I) : r i < r j ↔ (b i).card < (b j).card := by
  have c := (existence b).mp ⟨r,hr⟩
  constructor
  · intro h
    apply legal_size b c i j
    apply Nat.pos_of_ne_zero
    intro z
    have le := (zero b).mp z
    by_cases f : b i ⊆ b j
    · have eq := distinct (Subset.antisymm f le)
      subst j
      omega
    · have u := hr j i (Nat.pos_of_ne_zero (mt (zero b).mp f))
      omega
  · intro h
    exact hr i j (Nat.pos_of_ne_zero (fun z => (Nat.not_le_of_lt h)
      (card_le_card ((zero b).mp z))))

theorem gap_eq {i j : I} (h : b i ⊆ b j) :
    gap b i j = (b j).card - (b i).card := by
  rw [gap, (zero b).mpr h, Nat.add_zero, gain, card_sdiff_of_subset h]

theorem additive {r : I → ℕ} (hr : passes b r) {i j k : I}
    (ij : r i < r j) (jk : r j < r k) :
    gap b i k = gap b i j + gap b j k := by
  have s : ∀ x y, r x < r y → b x ⊆ b y := by
    intro x y h
    by_contra f
    have u := hr y x (Nat.pos_of_ne_zero (mt (zero b).mp f))
    omega
  have f := s i j ij
  have g := s j k jk
  rw [gap_eq b (s i k (lt_trans ij jk)), gap_eq b f, gap_eq b g]
  have := card_le_card f
  have := card_le_card g
  omega

/-- After rescaling, a nonempty proper coarse readout of a uniform
    n-symbol label has response coefficient n*indicator - size. -/
theorem survives (n k : ℕ) (hk : 0 < k) (hn : k < n) (hit : Bool) :
    (if hit then (n : ℤ) else 0) - k ≠ 0 := by
  cases hit <;> simp <;> omega

theorem coarse {n k : ℕ} (hk : 0 < k) (hn : k < n) (hit : Bool) (i j : I) :
    ((if hit then (n : ℤ) else 0) - k) * (gain b i j : ℤ) ≠ 0 ↔
      0 < gain b i j := by
  simp [survives n k hk hn hit]
  omega

#print axioms existence
#print axioms forced
#print axioms additive
#print axioms coarse
end StaticCells

namespace StaticCells
open Finset
variable {I K : Type} [Fintype I] [Fintype K]

/-- Integrate out the unbiased sign by evaluating the two possible factor
   products. Each left factor couples the central system to ONE U register,
   each right factor to ONE V register. No graph occurs in the selector. -/
theorem pairSum (A B : K → I → ℝ) (h : I → ℝ) (e z : ℝ) :
    (∑ c, ∑ i, ∑ j, ((1 + e * A c i) * (1 + z * h i * B c j) +
      (1 - e * A c i) * (1 - z * h i * B c j))/2) =
      (∑ _c : K, ∑ _i : I, ∑ _j : I, (1:ℝ)) +
      e*z * ∑ c, (∑ i, h i * A c i) * (∑ j, B c j) := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun c _ => ?_)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

/-- Summing out a two-valued program leaves a flat factor.
    A replacement prior acts by substituting its mean. -/
theorem internal_setting (r b u : ℝ) :
    (1+b)/2*(1+r*u) + (1-b)/2*(1-r*u) = 1+(r*b)*u := by ring
#print axioms pairSum
#print axioms internal_setting
end StaticCells
