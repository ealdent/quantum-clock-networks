import Formal.ClockOverlapPassage

/-! The entire unordered two-row distribution can also be granted.
Reverse an optional pairing and mix the two orientations in any
proportion. Both marginals stay fixed. This construction tests
extensions of the static description, without postulating one. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident Finset Classical
open Resident.Ring (Mask)
variable {n : ℕ} {f : Word n → ℂ} {e : Mask n ≃ Mask n}

abbrev Pairing (n : ℕ) := Word n → Word n → ℝ

def weight (f : Word n → ℂ) (x : Word n) := Complex.normSq (f x)

/-- x is the observed row, y the proposed predecessor. -/
def pairs (f : Word n → ℂ) (e : Mask n ≃ Mask n) (p : ℝ) : Pairing n := fun x y =>
  (if lift e x = y then p * weight f x else 0) +
  (if (lift e).symm x = y then (1-p) * weight f x else 0)

structure Possible (f : Word n → ℂ) (K : Pairing n) : Prop where
  nonneg : ∀ x y, 0 ≤ K x y
  first : ∀ x, ∑ y, K x y = weight f x
  second : ∀ y, ∑ x, K x y = weight f y
  localPair : ∀ x y, K x y ≠ 0 → ∃ i, y = compareCell (i,none) x

theorem first (f : Word n → ℂ) (e : Mask n ≃ Mask n) (p : ℝ) (x : Word n) :
    ∑ y, pairs f e p x y = weight f x := by
  simp [pairs,sum_add_distrib]
  ring

theorem reversed_pair (k : (device n).Fit f) (e : Mask n ≃ Mask n) (p : ℝ) (x y : Word n) :
    pairs f e p y x = pairs f e (1-p) x y := by
  have a (h : lift e y = x) : weight f x = weight f y := by
    rw [← h]
    exact congrArg Complex.normSq (congrFun (fixed_wave e k) y)
  have b (h : lift e x = y) : weight f y = weight f x := by
    rw [← h]
    exact congrArg Complex.normSq (congrFun (fixed_wave e k) x)
  rw [pairs,pairs,sub_sub_cancel,add_comm]
  simp only [Equiv.symm_apply_eq,eq_comm (a := x) (b := lift e y),
    eq_comm (a := y) (b := lift e x)]
  by_cases t : lift e x = y <;> by_cases u : lift e y = x <;> simp [t,u]
  all_goals first | simp [a u] | simp [b t]

theorem possible (k : (device n).Fit f) (s : Adjacent e) (t : Adjacent e.symm)
    {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) : Possible f (pairs f e p) := by
  refine ⟨?_,first _ _ _,?_,?_⟩
  · intro x y
    have a : 0 ≤ weight f x := Complex.normSq_nonneg _
    unfold pairs
    exact add_nonneg (by split; exact mul_nonneg lo a; exact le_rfl)
      (by split; exact mul_nonneg (sub_nonneg.mpr hi) a; exact le_rfl)
  · intro y
    simp_rw [reversed_pair k e p y]
    exact first _ _ _ _
  · intro x y ne
    by_cases a : lift e x = y
    · rw [← a]; exact s x
    by_cases b : (lift e).symm x = y
    · rw [← b]; exact t x
    simp [pairs,a,b] at ne

def unordered (K : Pairing n) (x y : Word n) := K x y + K y x

theorem same_pairs (k : (device n).Fit f) (e : Mask n ≃ Mask n) (p q : ℝ) :
    unordered (pairs f e p) = unordered (pairs f e q) := by
  funext x y
  rw [unordered,unordered,reversed_pair k e p x y,reversed_pair k e q x y]
  simp only [pairs]
  split_ifs <;> ring

theorem preserves {K : Pairing n} (h : 2 ≤ n) (s : Possible f K)
    {x y : Word n} (t : K x y ≠ 0) {X : Type} (d : Word n → X)
    (k : Invariant One d) : d x = d y := by
  obtain ⟨i,rfl⟩ := s.localPair x y t
  exact (k _ _ _ (here h (i,none) x)).symm

end ClockNetwork.Overlap.Wire
