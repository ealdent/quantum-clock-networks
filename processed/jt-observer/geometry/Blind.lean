import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/- Arbitrary finite reading resolution and arbitrary multiplicity. E and R
   are full matrix entries. The "clock" labels are not ordered. -/
open Finset
noncomputable section
namespace JTBlind
variable {ι σ : Type} [Fintype ι]

def pair (E R : ι → ι → ℂ) := ∑ i, ∑ j, E i j * R j i

def mask (c : ι → σ) (d : σ → σ → ℂ) (R : ι → ι → ℂ) :=
  fun i j => d (c i) (c j) * R i j

theorem duality (c : ι → σ) (d : σ → σ → ℂ) (E R : ι → ι → ℂ) :
    pair E (mask c d R) = pair (mask c (fun x y => d y x) E) R := by
  unfold pair mask
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Any effect controlled by the geometric reading is blind, even
    for a fully correlated density matrix with old memory. -/
theorem invisible (c : ι → σ) (d : σ → σ → ℂ) (diag : ∀ a, d a a = 1)
    (E R : ι → ι → ℂ) (loc : ∀ i j, c i ≠ c j → E i j = 0) :
    pair E (mask c d R) = pair E R := by
  rw [duality]
  congr 1
  funext i j
  by_cases eq : c i = c j
  · simp [mask, eq, diag]
  · simp [mask, loc i j eq]

omit [Fintype ι] in
/-- Characterization of fixed effects for strictly attenuated readings. -/
theorem fixed_iff (c : ι → σ) (d : σ → σ → ℂ) (diag : ∀ a, d a a = 1)
    (sep : ∀ a b, a ≠ b → d a b ≠ 1) (E : ι → ι → ℂ) :
    mask c d E = E ↔ ∀ i j, c i ≠ c j → E i j = 0 := by
  constructor
  · intro he i j hij
    have h : d (c i) (c j) * E i j = E i j := congrFun (congrFun he i) j
    have q : (d (c i) (c j) - 1) * E i j = 0 := by
      rw [sub_mul, h, one_mul, sub_self]
    exact (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr (sep _ _ hij))
  · intro h
    funext i j
    by_cases e : c i = c j
    · simp [mask,e,diag]
    · simp [mask,h i j e]

/-- A change of matter basis independently in each clock block commutes
    with the mask. L and A may include a clock-controlled detector. -/
theorem intertwine (c : ι → σ) (d : σ → σ → ℂ) (L A R : ι → ι → ℂ)
    (hl : ∀ i j, c i ≠ c j → L i j = 0)
    (ha : ∀ i j, c i ≠ c j → A i j = 0) (i j : ι) :
    (∑ k, ∑ m, L i k * mask c d R k m * A m j) =
      d (c i) (c j) * (∑ k, ∑ m, L i k * R k m * A m j) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  by_cases e : c i = c k
  · by_cases f : c m = c j
    · unfold mask
      rw [e,f]
      ring
    · simp [ha _ _ f]
  · simp [hl _ _ e]

#print axioms duality
#print axioms invisible
#print axioms fixed_iff
#print axioms intertwine
end JTBlind
