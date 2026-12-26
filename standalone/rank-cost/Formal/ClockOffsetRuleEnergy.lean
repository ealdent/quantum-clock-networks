import Formal.ClockOffsetSourceEnergy

/-!
The initialization projector and all five propagation
tests intertwine with the free Hamiltonian. Consequently
the entire preparation Hamiltonian respects free energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X) (F : Operator (Device d X)) (E : ℝ)

structure Conserving : Prop where
  herm : SymmetricOp F
  init : Eigen F E (initialState A B)
  one : ∀ x, Commute (first A x) F
  two : ∀ y, Commute (second B y) F
  save : Commute (write (offsets A B)) F

variable {E}
variable (h : Conserving A B F E)
include h
theorem checks_intertwine (u : Space d X → ℂ) :
    tests A B (liftDevice F u) = liftChecks F (tests A B u) := by
  funext t
  rcases t with ⟨p,a,z⟩
  simp only [liftChecks,held]
  change residual A B p (row (liftDevice F u) p) a z = F (residual A B p (row u p) a) z
  have s : row (liftDevice F u) p = fun l => F (row u p l) := funext (slice F u p)
  rw [s]
  cases a <;> simp only [residual,map_sub,commute_apply _ _ (h.one _),
    commute_apply _ _ (h.two _),commute_apply _ _ h.save]
  rw [h.herm,map_smul,show F (initialState A B) = _ from h.init,Selection.dot_scale_l,
    Complex.conj_ofReal,smul_smul,mul_comm]

theorem commutes (φ ψ : Source d) : Commute (law A B φ ψ) (liftDevice F) := by
  have g := gram_commutes _ _ (liftChecks F) (lift_sym _ h.herm)
    (hold_sym _ (hold_sym _ h.herm)) (checks_intertwine A B F h)
  exact (g.add_left (source_commutes F h.herm true φ)).add_left
    (source_commutes F h.herm false ψ)

end ClockNetwork.Offset
