import SliceDressedBase

/-! # Exact propagation and arbitrary initial data on the joint kernel -/
noncomputable section
namespace ADM.Slice.Dressed
open Quantum.TorusUnitary (Path)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f : Frame} {S : Finset X} {R R₀ d : Surface} {U W : Surface → Surface}
  {A : Path E} {h : ℝ} {T : Surface → ℝ}

variable {Ψ Φ : ↥(space A h T f S)}

/-- On a connected component all physical values are related by exactly
the prescribed propagator between the corresponding time readings. -/
theorem Solves.transport (hs : Solves Ψ) (hh : h ≠ 0) (hc : Connected f S R₀ R) :
    Ψ.val R = A.U h⁻¹ (T R₀) (T R) (Ψ.val R₀) := by
  have eq := Solution.connected ((solves_iff Ψ).mp hs) hh hc
  rw [undress_apply, undress_apply] at eq
  have hq := congrArg (A.U h⁻¹ 0 (T R)) eq
  rw [A.U_cocycle, A.U_inverse] at hq
  exact hq.symm

theorem Solves.inner (hs : Solves Ψ) (ht : Solves Φ) (hh : h ≠ 0)
    (hc : Connected f S R₀ R) :
    ⟪Ψ.val R,Φ.val R⟫_ℂ = ⟪Ψ.val R₀,Φ.val R₀⟫_ℂ := by
  rw [hs.transport hh hc, ht.transport hh hc]
  exact (A.evolve h⁻¹ (T R₀) (T R)).inner_map_map _ _

/-- Use the same integration constant in every component. This choice
provides a right inverse of evaluation at an arbitrary base surface. -/
def initial (A : Path E) (h : ℝ) (T : Surface → ℝ) (f : Frame) (S : Finset X)
    (R₀ : Surface) : E →ₗ[ℂ] ↥(space A h T f S) where
  toFun v := dress A h T f S
    ⟨fun _ => A.U h⁻¹ (T R₀) 0 v, Test.const f S _⟩
  map_add' v w := by
    rw [← map_add]
    apply congrArg (dress A h T f S)
    exact Subtype.ext (funext fun _ => map_add (A.U h⁻¹ (T R₀) 0) v w)
  map_smul' c v := by
    change _ = c • dress A h T f S _
    rw [← map_smul]
    apply congrArg (dress A h T f S)
    exact Subtype.ext (funext fun _ => map_smul (A.U h⁻¹ (T R₀) 0) c v)

theorem initial_solves (v : E) : Solves (initial A h T f S R₀ v) :=
  (solves_dress _).mpr (Solution.constant _ _ _ _)

theorem initial_apply (v : E) (R : Surface) :
    (initial A h T f S R₀ v).val R = A.U h⁻¹ (T R₀) (T R) v :=
  A.U_cocycle _ _ _ _ _

theorem initial_at (v : E) : (initial A h T f S R₀ v).val R₀ = v :=
  A.U_inverse _ _ _ _

theorem onto (A : Path E) (h : ℝ) (T : Surface → ℝ) (f : Frame) (S : Finset X)
    (R₀ : Surface) (v : E) : ∃ Ψ : ↥(space A h T f S), Solves Ψ ∧ Ψ.val R₀ = v :=
  ⟨initial A h T f S R₀ v, initial_solves v, initial_at v⟩

theorem Solves.unique_on (hs : Solves Ψ) (ht : Solves Φ) (hh : h ≠ 0)
    (he : Ψ.val R₀ = Φ.val R₀) (hc : Connected f S R₀ R) :
    Ψ.val R = Φ.val R := by
  rw [hs.transport hh hc, ht.transport hh hc, he]

#print axioms Solves.transport
#print axioms Solves.inner
#print axioms initial_solves
#print axioms initial_apply
#print axioms onto
#print axioms Solves.unique_on

end ADM.Slice.Dressed
