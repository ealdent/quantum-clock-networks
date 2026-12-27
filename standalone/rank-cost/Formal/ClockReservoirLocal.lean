import Formal.ClockReservoirDiluted

/-!
Lift a complete last-flag meter to the physical clock
and implement its diluted version with one normalized
measurement conserving a fixed interacting Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
variable (n : ℕ) [NeZero n] {m : ℕ} [NeZero m] (Q : Meter m (Flag.Window d))

theorem local_forms (u v : Space d X → ℂ) (k : ZMod m) :
    dot u (lift (effect Q k) X v) =
      ∑ p, ∑ i, ∑ j, ∑ z, Q.effect k (part u p i j z) (part v p i j z) := by
  rw [inner_partition]
  simp only [local_action,Flag.form]

theorem local_povm : POVM (fun k => lift (effect Q k) X) := by
  apply assembled _ (fun k => lift_symmetric _ (hermitian Q k))
  · intro k u
    rw [mean,local_forms]
    simp only [Complex.re_sum]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => Q.nonneg ..
  intro u v
  simp only [local_forms]
  rw [inner_partition u v,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => Q.total _ _

variable (a : ℝ) (φ ψ : Source d) {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (s : SymmetricOp G)
def auxiliary := clock (system_herm φ ψ P a s) n
theorem joint_local :
    implements (system φ ψ P a) (auxiliary n a φ ψ P s)
      (fun k => lift (effect (diluted n Q) k) (Bank d X)) := by
  simp only [diluted_lift]
  exact every_measurement _ _ _ (local_povm Q)

theorem local_rule :
    Apparatus.permitted (auxiliary n a φ ψ P s) a φ ψ P (diluted n Q) :=
  realizes _ _ (joint_local n Q a φ ψ P s)

end ClockNetwork.Reservoir
