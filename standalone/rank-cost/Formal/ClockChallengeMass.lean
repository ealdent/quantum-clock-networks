import Formal.ClockChallengePartition

/-!
Elementary event calculus for the energy distribution.
Degeneracies and energy levels of probability zero are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n : ℕ} {g : Fin n → ℝ}

variable (p : Law I) {A B : Set ℝ}

theorem mass_nn (A : Set ℝ) : 0 ≤ p.mass A 0 :=
  sum_nonneg fun i _ => ite_nonneg (p.nonneg i) le_rfl

theorem monotone_mass (u : A ⊆ B) : p.mass A 0 ≤ p.mass B 0 := by
  apply sum_le_sum
  intro i _
  by_cases a : p.takes A 0 i
  · have b : p.takes B 0 i := u a
    rw [if_pos a,if_pos b]
  rw [if_neg a]
  exact ite_nonneg (p.nonneg i) le_rfl

theorem add_mass (u : Disjoint A B) : p.mass (A ∪ B) 0 = p.mass A 0 + p.mass B 0 := by
  rw [Law.mass,Law.mass,Law.mass,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e : p.takes (A ∪ B) 0 i ↔ p.takes A 0 i ∨ p.takes B 0 i := Iff.rfl
  by_cases a : p.takes A 0 i
  · have b : ¬p.takes B 0 i := Set.disjoint_left.mp u a
    simp [e,a,b]
  simp [e,a]

def block (g : Fin n → ℝ) (k : ℕ) (x : ℝ) := p.mass (coset g k x) 0

theorem at_least (k : ℕ) (x : ℝ) : atom p 0 x ≤ block p g k x :=
  monotone_mass p (Set.singleton_subset_iff.mpr (inside x k))

theorem occupied {i : I} (h : 0 < p.prob i) (k : ℕ) : 0 < block p g k (p.level i) :=
  (h.trans_le (contributes p i)).trans_le (at_least p k _)

end ClockNetwork.Challenge
