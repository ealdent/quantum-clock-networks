import SliceMultiTransportCommute

/-! # The marked physical class and evaluation of observables -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Multi.Transport
open Pair Sample Dressed
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ)
  (A : Path E) (T : Surface → ℝ)
  {S : Finset X} {N M : X → ℝ} {B C : X → X}
  (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

def original {S : Finset X} {Ψ : ↥(space A h T (chart F i₀) S)}
    (hs : Solves F i₀ P h A T Ψ) : ↥(solutions F i₀ P S h) :=
  ⟨(dress A h T (chart F i₀) S).symm Ψ,(solves_iff _ _ _ _ _ _ Ψ).mp @hs⟩

theorem class_at {Ψ : ↥(space A h T (chart F i₀) S)}
    (hs : Solves F i₀ P h A T Ψ) {R : Surface} (hr : T R = 0) :
    physical F i₀ P S h R (Submodule.Quotient.mk (original F i₀ P h A T hs)) =
      Ψ.val R := by
  rw [physical_apply]
  change A.U h⁻¹ (T R) 0 (Ψ.val R) = _
  rw [hr,A.U_self]
  rfl

theorem class_lift (L : Op E) (R : Surface) {Ψ : ↥(space A h T (chart F i₀) S)}
    (hs : Solves F i₀ P h A T Ψ)
    (hl : Solves F i₀ P h A T (lift F i₀ h A T S L Ψ)) :
    onPhysical F i₀ P S h R L (Submodule.Quotient.mk (original F i₀ P h A T hs)) =
      Submodule.Quotient.mk (original F i₀ P h A T hl) := by
  apply (physical F i₀ P S h R).injective
  rw [physical_action,physical_apply,physical_apply]
  change L (A.U h⁻¹ (T R) 0 (Ψ.val R)) =
    A.U h⁻¹ (T R) 0 (A.U h⁻¹ 0 (T R) (L (A.U h⁻¹ (T R) 0 (Ψ.val R))))
  rw [A.U_inverse]

theorem expectation [DecidableEq ι] (L : Op E) (hh : h ≠ 0)
    (hp : ∀ i j, P i * P j = if i = j then P i else 0) (ht : ∑ i, P i = 1)
    {Ψ : ↥(space A h T (chart F i₀) S)} (hs : Solves F i₀ P h A T Ψ)
    {R₀ R : Surface} (hr : T R₀ = 0) (hc : Connected (chart F i₀) S R₀ R) :
    ⟪Ψ.val R,(lift F i₀ h A T S L Ψ).val R⟫_ℂ = ⟪Ψ.val R₀,L (Ψ.val R₀)⟫_ℂ := by
  have hd : Dressed.Solves Ψ := (kernel _ _ _ _ _ _ hh hp ht Ψ).mp @hs
  rw [lift_apply,hd.transport hh hc,hr,rotate_on]
  exact (A.evolve h⁻¹ 0 (T R)).inner_map_map _ _
#print axioms class_at
#print axioms class_lift
#print axioms expectation

end Multi.Transport

end ADM.Slice
