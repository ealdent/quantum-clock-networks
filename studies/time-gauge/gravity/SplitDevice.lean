import SplitDeviceGroup
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # State-independent spectral resolution of a finite-rank self-adjoint operator -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]


variable [CompleteSpace H] {A : H →L[ℂ] H}

/-- There is a finite resolution of the identity with a label for zero and at
most one additional label per dimension of the range. The zero component can
vanish when the operator is invertible. -/
theorem device_bounded (hs : IsSelfAdjoint A)
    (hfin : FiniteDimensional ℂ (LinearMap.range A.toLinearMap)) :
    ∃ D : Device A, D.m ≤ Module.finrank ℂ (LinearMap.range A.toLinearMap) + 1 ∧
      ∃ i, D.E i = 0 := by
  let F := A.toLinearMap
  let W := LinearMap.range F
  letI : FiniteDimensional ℂ W := hfin
  have hr : ∀ x ∈ W, F x ∈ W := fun x _ => ⟨x,rfl⟩
  let T := F.restrict hr
  have hF : F.IsSymmetric := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hs
  have hT : T.IsSymmetric := fun x y => hF x y
  let m := Module.finrank ℂ W
  let e := hT.eigenvectorBasis (rfl : Module.finrank ℂ W = m)
  let a := hT.eigenvalues (rfl : Module.finrank ℂ W = m)
  let P : Fin m → H →L[ℂ] H := fun i =>
    ((innerSL ℂ (e i)).comp W.orthogonalProjection).smulRight (e i : H)
  have htot (x : H) : (∑ i, P i x) = W.starProjection x := by
    have hh := congrArg Subtype.val (e.sum_repr' (W.orthogonalProjection x))
    simpa only [P,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
      innerSL_apply,Submodule.coe_sum,Submodule.coe_smul] using hh
  have heig (i : Fin m) (x : H) : A (P i x) = (a i : ℂ) • P i x := by
    have hh : A (e i : H) = (a i : ℂ) • (e i : H) :=
      congrArg Subtype.val (hT.apply_eigenvectorBasis (rfl : Module.finrank ℂ W = m) i)
    simp only [P,ContinuousLinearMap.smulRight_apply,map_smul,hh]
    exact smul_comm _ _ _
  let Z := ContinuousLinearMap.id ℂ H - W.starProjection
  have hz (x : H) : A (Z x) = 0 := by
    have ho : Z x ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hz' := (Submodule.mem_orthogonal W (Z x)).mp ho (F (F (Z x))) ⟨F (Z x),rfl⟩
    rw [hF (F (Z x)) (Z x)] at hz'
    exact (inner_self_eq_zero (𝕜:=ℂ)).mp hz'
  let E : Option (Fin m) → ℝ := fun i => i.elim 0 a
  let U : Option (Fin m) → H →L[ℂ] H := fun i => i.elim Z P
  have ht (x : H) : ∑ i, U i x = x := by
    rw [Fintype.sum_option]
    change (x - W.starProjection x) + (∑ i, P i x) = x
    rw [htot,sub_add_cancel]
  have hE (i : Option (Fin m)) (x : H) : A (U i x) = (E i:ℂ) • U i x := by
    cases i with
    | none =>
      change A (Z x) = ((0:ℝ):ℂ) • Z x
      rw [hz,Complex.ofReal_zero,zero_smul]
    | some i => exact heig i x
  obtain ⟨D,hd,he⟩ := device_of_components E U ht hE
  exact ⟨D,by simpa only [Fintype.card_option,Fintype.card_fin] using hd,he none⟩

/-- A common finite spectral resolution exists for all vectors. -/
theorem device_nonempty (hs : IsSelfAdjoint A)
    (hfin : FiniteDimensional ℂ (LinearMap.range A.toLinearMap)) :
    Nonempty (Device A) := by
  obtain ⟨D,_,_⟩ := device_bounded hs hfin
  exact ⟨D⟩

#print axioms device_bounded
#print axioms device_nonempty
end ADM.Split.Clock
