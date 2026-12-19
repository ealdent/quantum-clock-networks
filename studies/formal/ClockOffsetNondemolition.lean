import Formal.ClockOffsetPointer

/-!
The pointer has zero Hamiltonian. On the full Hilbert
space the writing unitary commutes with total free energy.
Every definite offset can be recorded without disturbing it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open Witness
variable (B : Family (ZMod d) X) (s j : ZMod d)

omit [Fintype X] [NeZero d] in
theorem energy_attach {F : Operator X} {r : ℝ} {u : X → ℂ} (e : Eigen F r u)
    (v : ZMod d → ℂ) : Eigen (joined F 0) r (attach u v) := by
  funext z
  change F (fun x => u x * v z.2) z.1 + (0:ℂ) = r * (u z.1 * v z.2)
  have h : (fun x => u x * v z.2) = v z.2 • u := funext fun _ => mul_comm ..
  rw [h,map_smul,show F u = _ from e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem write_conserves {F : Operator X} (h : SymmetricOp F) (e : ZMod d → ℝ)
    (g : ∀ i, Eigen F (e i) (B.vec i)) :
    Commute (write B) (joined F (0:Operator (ZMod d))) := by
  have z : SymmetricOp (0:Operator (ZMod d)) := by
    intro u v;simp [dot]
  exact conserved (modes B) tune (joined_sym _ _ h z) (fun p => e p.1)
    (fun p => energy_attach (g p.1) _)

theorem write_unitary :
    (∀ u v, dot (write B u) (write B v) = dot u v) ∧
    (∀ u, gate (modes B) (-tune) (write B u) = u) ∧
    (∀ u, write B (gate (modes B) (-tune) u) = u) :=
  ⟨preserves (modes B) tune,round_trip (modes B) tune,undo (modes B) tune⟩

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
theorem clock_record (h : SymmetricOp G) (d : ℕ) [NeZero d] :
    Commute (write (comparison P d))
      (joined (independentOp (copies G (Slots d))) (0:Operator (ZMod d))) ∧
    ∀ s j : ZMod d, write (comparison P d) (attach ((comparison P d).vec s) (Meter.ket j)) =
      attach ((comparison P d).vec s) (Meter.ket (j+s)) :=
  ⟨write_conserves _ (pair_sym _ (copies_sym _ h))
    (fun _ => Register.total d δ) (comparison_energy P),translate_pointer _⟩

end ClockNetwork.Offset
