import ModularTime.DiscZero
import Mathlib.Analysis.Normed.Operator.Completeness

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A contractive linear relation with dense domain determines an operator. -/
theorem build [CompleteSpace H] (S : Submodule ℂ (H × H))
    (c : ∀ x ∈ S, ‖x.2‖ ≤ ‖x.1‖) (d : Dense (Prod.fst '' (S:Set (H × H)))) :
    ∃ T : H →L[ℂ] H, ∀ x ∈ S, T x.1 = x.2 := by
  have eq {x y : H × H} (a : x ∈ S) (b : y ∈ S) (e : x.1 = y.1) :
      x.2 = y.2 := by
    have g := c _ (S.sub_mem a b)
    simpa [e,sub_eq_zero] using g
  let L := S.map (LinearMap.fst ℂ H H)
  have mem (x : L) : ∃ y ∈ S, y.1 = x.val := x.property
  choose a g m using mem
  let A : L →ₗ[ℂ] H :=
    { toFun := fun x => (a x).2
      map_add' := fun x y => eq (g _) (S.add_mem (g x) (g y)) (by simp [m])
      map_smul' := fun r x => eq (g _) (S.smul_mem r (g x)) (by simp [m]) }
  let B := A.mkContinuous 1 (fun x => by
    have t := c (a x) (g x)
    rw [m] at t
    rw [one_mul]
    exact t)
  have D : DenseRange L.subtypeL := by
    apply denseRange_subtype_val.mpr
    exact d
  have U : IsUniformInducing L.subtypeL :=
    (show Isometry L.subtypeL from fun _ _ => rfl).isUniformInducing
  refine ⟨B.extend L.subtypeL D U, fun x t => ?_⟩
  let y : L := ⟨x.1,x,t,rfl⟩
  change B.extend L.subtypeL D U (L.subtypeL y) = x.2
  rw [ContinuousLinearMap.extend_eq]
  exact eq (g y) t (m y)

end ModularTime.Comparison.Noise
end
