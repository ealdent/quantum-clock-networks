import Formal.ClockWitnessCancel

/-!
One can turn every state at its mean energy into an exact
eigenstate by a static, possibly global term. The necessary
size on that state is also sufficient on the whole space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X]

def BoundedBy (V : Operator X) (b : ℝ) := ∀ x, weight (V x) ≤ b*weight x
variable (F V : Operator X) (e : ℝ) (u : X → ℂ)

theorem size_on_state (h : Eigen (F+V) e u) :
    error F e u = weight (V u) := by
  have k : miss F e u = -V u := by
    rw [miss,← show _ = (e:ℂ) • u from h,LinearMap.add_apply];abel
  simp only [error,k,weight,Pi.neg_apply,Complex.normSq_neg]

theorem correction (s : SymmetricOp F) (q : weight u = 1)
    (h : ∀ r, error F e u ≤ error F r u) :
    ∃ W : Operator X, SymmetricOp W ∧ BoundedBy W (error F e u) ∧
      Eigen (F+W) e u ∧ weight (W u) = error F e u := by
  have o := centered F e u s q h
  let W := cancel u (miss F e u)
  have z : Eigen (F+W) e u := by
    rw [Eigen,LinearMap.add_apply,show W u = _ from hits _ _ q o,miss];abel
  exact ⟨W,symmetric _ _,bounded _ _ q o,z,(size_on_state _ _ _ _ z).symm⟩

theorem zero_sym : SymmetricOp (0:Operator X) := by
  intro u v
  simp [dot]

end ClockNetwork.Witness
