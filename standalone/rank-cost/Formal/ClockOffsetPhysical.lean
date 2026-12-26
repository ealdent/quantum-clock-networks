import Formal.ClockOffsetRuleEnergy

/-!
The general model applies to the clock register of
equal two-level rings. Every encoded policy has the
same exact additive free energy on the full space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Witness
variable {G : Operator X} {δ : ℝ} (P : Pair G δ)

def deviceEnergy (G : Operator X) (d : ℕ) [NeZero d] : Operator (Device d (Bank d X)) :=
  joined (independentOp (copies G (Slots d))) 0

theorem signal_energy (s j : ZMod d) :
    Eigen (deviceEnergy G d) (Register.total d δ) (signal (left P d) (right P d) s j) :=
  energy_attach (comparison_energy P s) _

theorem conserves (h : SymmetricOp G) (d : ℕ) [NeZero d] :
    Conserving (left P d) (right P d) (deviceEnergy G d) (Register.total d δ) := by
  refine ⟨joined_sym _ _ (pair_sym _ (copies_sym _ h)) zero_sym,signal_energy P 0 0,?_,?_,
    (clock_record P h d).1⟩
  · intro x
    have g := dial_conserves (left P d) x (copies_sym _ h)
      (fun k => Register.total d δ - level δ k) (fun k => left_energy k P)
    exact lift_commute _ _ _ _ (lift_commute _ _ _ _ g (Commute.zero_left (copies G (Slots d))))
      (Commute.zero_left 0)
  intro y
  have g := dial_conserves (right P d) (-y) (copies_sym _ h) (level δ) (fun k => right_energy k P)
  exact lift_commute _ _ _ _ (lift_commute _ _ _ _ (Commute.zero_left (copies G (Slots d))) g)
    (Commute.zero_left 0)

theorem policy_energy (z : Policy d) :
    Eigen (liftDevice (deviceEnergy G d)) (Register.total d δ) (encode (left P d) (right P d) z) := by
  funext t
  rcases t with ⟨p,l,k⟩
  change row (liftDevice (deviceEnergy G d) _) p l k =
    ((Register.total d δ:ℂ) • row (encode (left P d) (right P d) z) p l) k
  rw [slice,solution,map_smul,answer]
  split
  · rw [show deviceEnergy G d (signal (left P d) (right P d) (lag p l) (record p l)) = _
      from signal_energy P _ _,smul_comm]
  simp

end ClockNetwork.Offset
