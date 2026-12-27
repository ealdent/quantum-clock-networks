import Formal.ClockFlagLift

/-!
Represent any one outcome of any local meter by its
operator on the whole clock. The observed statistics at
full visibility are its ordinary expectation values.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable {r : ℕ} [NeZero r]
variable (Q : Meter r (Window d)) (k : ZMod r)

def effect : Operator (Window d) where
  toFun v i := Q.effect k (Meter.ket i) v
  map_add' v w := by
    funext i
    simpa using Q.linear k (Meter.ket i) v w 1 1
  map_smul' a v := funext fun i => Q.scaled k (Meter.ket i) v a

theorem form (u v : Window d → ℂ) :
    dot u (effect Q k v) = Q.effect k u v := by
  have t := Q.resolve k u v univ
  have g : (fun x => ∑ z, u z*Meter.ket z x) = u := by funext x;simp [Meter.ket]
  rw [g] at t
  exact t.symm

theorem hermitian : SymmetricOp (effect Q k) := by
  intro u v
  rw [form,← dual v,form,Q.adjoint]

theorem probability (u : Space d X → ℂ) :
    (dot u (lift (effect Q k) X u)).re = observe Q 1 u k := by
  rw [inner_partition,observe,localSum]
  simp only [Complex.re_sum,local_action,form,noisy,expect]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => ?_
  ring

theorem preserves (G : Operator (X × X)) :
    Commute (lift (effect Q k) X) (liftDevice (Witness.joined G 0)) := free _ G

end ClockNetwork.Flag
