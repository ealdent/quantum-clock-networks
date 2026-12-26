import Formal.ClockGroupedClock

/-!
Replace the dimension-dependent variance constant in the readout
bounds. The binary task now has a uniform ceiling for every dial size.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Reservoir Flag
variable (m : ℕ) [NeZero m] (a : ℝ) (ε : ℝ) (i : 0 < ε) (j : ε ≤ 1)

def rate (a : ℝ) (m : ℕ) := (5*m/7)*(89*a^2)

include i j in
theorem spend :
    letI : NeZero (Reservoir.length m ε) := ⟨(length_pos m ε i j).ne'⟩
    ε * (reference (Reservoir.length m ε) a).variance ≤ rate a m := by
  letI : NeZero (Reservoir.length m ε) := ⟨(length_pos m ε i j).ne'⟩
  rw [variance,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tolerance m ε i j).2 (by positivity)

variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G) (f : weight φ = 1) (l : weight ψ = 1)
variable (η : ℝ) (x z y : ZMod d) {b : ℝ} (h : 0 ≤ b) (k : b ≤ 1)
variable (u : 0 ≤ η) (v : η ≤ 1)
include s i j f l h k u v

theorem guess_price :
    guessCost a φ ψ P η y ε b ≤ rate a d/ε := by
  let n := Reservoir.length d ε
  letI : NeZero n := ⟨(length_pos d ε i j).ne'⟩
  have g : nearGuess P η y ε b (diluted n (reader d η)) := by
    rw [nearGuess,sub_le_comm,guess_loss _ _ _ h k]
    exact (mul_le_of_le_one_right (error_nn _ _) (advantage η h k u v)).trans
      (tolerance d ε i j).1
  have m := feasible a φ ψ P _ _ _ (local_rule a φ ψ P s f l n (reader d η)) g
  refine (csInf_le (priced a φ ψ P _) m).trans ?_
  rw [le_div_iff₀ i,mul_comm]
  exact spend d a ε i j

theorem event_price (e : x ≠ z) :
    eventCost a φ ψ P η x z y ε b ≤ rate a 2/ε := by
  let n := Reservoir.length 2 ε
  letI : NeZero n := ⟨(length_pos 2 ε i j).ne'⟩
  obtain ⟨M,q⟩ := (Flag.separation (left P d) (right P d) η x z y e h k).1
  have g : nearEvent P η x z y ε b (diluted n M) := by
    rw [nearEvent,sub_le_comm,event_loss _ _ _ _ _ h k _ _ _ q]
    exact (mul_le_of_le_one_right (error_nn _ _) (binary_bound η h k u v)).trans
      (tolerance 2 ε i j).1
  have m := feasible a φ ψ P _ _ _ (local_rule a φ ψ P s f l n M) g
  refine (csInf_le (priced a φ ψ P _) m).trans ?_
  rw [le_div_iff₀ i,mul_comm]
  exact spend 2 a ε i j

end ClockNetwork.Grouped
