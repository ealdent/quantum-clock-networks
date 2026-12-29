import Overlap
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/- Readings that move without jumps are always linked. -/
namespace Linked
open Overlap
open scoped InnerProductSpace

variable {R J S : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup S] [Module ℂ S] [TopologicalSpace R]

/-- **Readings without jumps are linked.** The readings may form a line, a circle or any other connected space. It is enough that their overlap changes without jumps. -/
theorem all_linked [PreconnectedSpace R] (D : Dial ℂ R J S) (c₁ : ∀ r, Continuous fun r' => D.ov r r') (c₂ : ∀ r', Continuous fun r => D.ov r r') (r r' : R) : D.Linked r r' := by
  have opn : IsOpen {x | D.Linked r x} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [(c₁ x).continuousAt.eventually_ne (D.real x)] with y hy
    exact Relation.ReflTransGen.tail hx hy
  have cls : IsClosed {x | D.Linked r x} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [(c₂ x).continuousAt.eventually_ne (D.real x)] with y hy hr
    exact hx (Relation.ReflTransGen.tail hr hy)
  have := IsClopen.eq_univ ⟨cls, opn⟩ ⟨r, Relation.ReflTransGen.refl⟩
  exact Set.eq_univ_iff_forall.mp this r'

/-- The clock is any quantum system, and `c r` is its state at the reading `r`. The joint space is the usual one. -/
noncomputable def clock {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] (c : R → C) (nz : ∀ r, c r ≠ 0) : Dial ℂ R (TensorProduct ℂ C S) S :=
  usual c (fun r => (innerSL ℂ (c r)).toLinearMap) fun r => by simpa using nz r

/-- **Every clock whose state moves without jumps fixes the history.** Let `c r` be the states of the clock. They need not be orthogonal and may move in any way. A change of description that keeps the
    question whether the clock is in the state `c r`, for every `r`, does one and the same thing to the rest of the universe at all readings. -/
theorem history [PreconnectedSpace R] [Nonempty R] {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] {c : R → C} (nz : ∀ r, c r ≠ 0) (cont : Continuous c)
    {W : TensorProduct ℂ C S →ₗ[ℂ] TensorProduct ℂ C S} (h : (clock (S := S) c nz).Keeps W) :
    ∃ U : S →ₗ[ℂ] S, (∀ r u, W (c r ⊗ₜ u) = c r ⊗ₜ U u) ∧ ∀ r Ψ, (clock (S := S) c nz).get r (W Ψ) = U ((clock (S := S) c nz).get r Ψ) :=
  one_frame h (all_linked _ (fun r => (continuous_const.inner cont : Continuous fun r' => ⟪c r, c r'⟫_ℂ)) fun r' => (cont.inner continuous_const : Continuous fun r => ⟪c r, c r'⟫_ℂ))

/-- So change is a fact: the state of the rest differs between two readings in one description if and only if it does in the other. -/
theorem change [PreconnectedSpace R] {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C] {c : R → C} (nz : ∀ r, c r ≠ 0) (cont : Continuous c)
    {W : TensorProduct ℂ C S →ₗ[ℂ] TensorProduct ℂ C S} (h : (clock (S := S) c nz).Keeps W) (inj : Function.Injective W) (Ψ : TensorProduct ℂ C S) (r r' : R) :
    (∃ z : ℂ, (clock (S := S) c nz).get r (W Ψ) = z • (clock (S := S) c nz).get r' (W Ψ)) ↔ ∃ z : ℂ, (clock (S := S) c nz).get r Ψ = z • (clock (S := S) c nz).get r' Ψ :=
  change_stays_from h (all_linked _ (fun r => (continuous_const.inner cont : Continuous fun r' => ⟪c r, c r'⟫_ℂ)) fun r' => (cont.inner continuous_const : Continuous fun r => ⟪c r, c r'⟫_ℂ)) inj Ψ r r'

#print axioms all_linked
#print axioms history
#print axioms change
end Linked
