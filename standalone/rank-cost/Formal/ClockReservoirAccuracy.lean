import Formal.ClockReservoirGaps

/-!
Upper resource bounds at any requested positive
shortfall, with a full measurement commuting with one
fixed interacting law and calibrated on every input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G)
variable (η : ℝ) (x z y : ZMod d) {b : ℝ} (h : 0 ≤ b) (k : b ≤ 1)
variable (u : 0 ≤ η) (v : η ≤ 1)
variable (ε : ℝ) (i : 0 < ε) (j : ε ≤ 1)
abbrev Physical (d : ℕ) [NeZero d] (X : Type) := Space d (Bank d X)
def ceilingCost (m : ℕ) := 5*m/7 * cost (system_herm φ ψ P a s)
def common {m : ℕ} [NeZero m] (r : Reference Y) (Q : Meter m (Window d)) :=
  implements (system φ ψ P a) r (fun k => lift (effect Q k) (Bank d X))
theorem compatible {m : ℕ} [NeZero m] (r : Reference Y) (M : Meter m (Window d))
    (p : common a φ ψ P r M) : Apparatus.permitted r a φ ψ P M := realizes _ _ p

include i j
theorem spend (m : ℕ) [NeZero m] :
    letI : NeZero (length m ε) := ⟨(length_pos m ε i j).ne'⟩
    ε * (auxiliary (length m ε) a φ ψ P s).variance ≤ ceilingCost a φ ψ P s m := by
  letI : NeZero (length m ε) := ⟨(length_pos m ε i j).ne'⟩
  rw [auxiliary,exact_cost,← mul_assoc,ceilingCost]
  exact mul_le_mul_of_nonneg_right (tolerance m ε i j).2 (cost_nonneg _)

include h k u v
theorem finite_guess :
    ∃ r : Reference (Memory (Physical d X) (length d ε)),
      ε * r.variance ≤ ceilingCost a φ ψ P s d ∧
      ∃ Q : Meter d (Window d), common a φ ψ P r Q ∧
        Flag.optimum d η b - ε ≤ Flag.guess Q η (left P d) (right P d) y b := by
  letI : NeZero (length d ε) := ⟨(length_pos d ε i j).ne'⟩
  refine ⟨_,spend a φ ψ P s ε i j d,_,joint_local _ (reader d η) a φ ψ P s,?_⟩
  rw [sub_le_comm,guess_loss _ _ _ h k]
  exact (mul_le_of_le_one_right (error_nn _ _) (advantage η h k u v)).trans
    (tolerance d ε i j).1

theorem finite_event (e : x ≠ z) :
    ∃ r : Reference (Memory (Physical d X) (length 2 ε)),
      ε * r.variance ≤ ceilingCost a φ ψ P s 2 ∧
      ∃ Q : Meter 2 (Window d), common a φ ψ P r Q ∧
        b*Flag.factor η/5 - ε ≤ |impact (left P d) (right P d) η x z y b Q 0| := by
  letI : NeZero (length 2 ε) := ⟨(length_pos 2 ε i j).ne'⟩
  obtain ⟨M,g⟩ := (Flag.separation (left P d) (right P d) η x z y e h k).1
  refine ⟨_,spend a φ ψ P s ε i j 2,_,joint_local _ M a φ ψ P s,?_⟩
  rw [sub_le_comm,event_loss _ _ _ _ _ h k _ _ _ g]
  exact (mul_le_of_le_one_right (error_nn _ _) (binary_bound η h k u v)).trans
    (tolerance 2 ε i j).1

end ClockNetwork.Reservoir
