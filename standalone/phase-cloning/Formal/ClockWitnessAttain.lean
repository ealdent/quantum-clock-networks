import Formal.ClockWitnessCoefficients

/-!
Every supporting line touches the performance of an
explicit pure eigenstate. The observer can itself be an
identical third bank using its original time readout.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {F : Operator (X × X)} {H : Operator Y} {E δ : ℝ}
variable {A B : Family (ZMod d) X} {C : Family (ZMod d) Y}

theorem saturating (f : Ladder F A B E δ)
    (g : ∀ z, Eigen H (level δ z) (C.vec z)) {a : ℝ} (h : 0 ≤ a) :
    ∃ u, weight u = 1 ∧ Eigen (joined F H) (E+level δ (center d)) u ∧
      success A B u = accuracy d a ∧ three A B (inverse C).detector u =
        factor d a * (1 + a * (1 - accuracy d a)) := by
  refine ⟨array A B C (amplitude a),?_,array_energy _ f g,array_agreement ..,?_⟩
  · rw [array_weight,normalized h]
  rw [array_score,← optimal_score h];rfl

variable {G : Operator X} (P : Pair G δ)
def freeThree (G : Operator X) (d : ℕ) :=
  joined (independentOp (copies G (Slots d))) (copies G (Slots d))

def third (P : Pair G δ) (d : ℕ) [NeZero d] := (inverse (right P d)).detector

theorem three_banks (d : ℕ) [NeZero d] {a : ℝ} (h : 0 ≤ a) :
    ∃ u, weight u = 1 ∧ Eigen (freeThree G d) (Register.total d δ + level δ (center d)) u ∧
      success (left P d) (right P d) u = accuracy d a ∧
      three (left P d) (right P d) (third P d) u = optimum d a := by
  rw [optimal_score h]
  exact saturating (bank_ladder P d) (fun z => right_energy z P) h

theorem best_even (hd : Even d) :
    ∃ u, weight u = 1 ∧ Eigen (freeThree G d) (Register.total d δ + level δ (center d)) u ∧
      three (left P d) (right P d) (third P d) u = 3/4 := by
  obtain ⟨u,n,g,_,e⟩ := three_banks P d (le_refl (0:ℝ))
  rw [optimal_score (le_refl (0:ℝ)),zero_mul,add_zero,mul_one,even_ticks hd] at e
  exact ⟨u,n,g,e⟩

theorem best_odd (hd : Odd d) :
    ∃ u, weight u = 1 ∧ Eigen (freeThree G d) (Register.total d δ + level δ (center d)) u ∧
      three (left P d) (right P d) (third P d) u = 3/4 + 1/(4*(d:ℝ)^2) := by
  obtain ⟨u,n,g,_,e⟩ := three_banks P d (le_refl (0:ℝ))
  rw [optimal_score (le_refl (0:ℝ)),zero_mul,add_zero,mul_one,odd_ticks hd] at e
  exact ⟨u,n,g,e⟩

end ClockNetwork.Witness
