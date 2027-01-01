import SplitSliceBase
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Geometry-to-clock slices of arbitrary square-summable joint states -/
noncomputable section
namespace ADM.Split.Clock
open scoped InnerProductSpace
open Finset
set_option maxHeartbeats 700000

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {κ : Type}

omit [InnerProductSpace ℂ H] in
theorem state_hasSum (χ : ℓ²(κ,H)) : HasSum (fun i => ‖χ i‖^2) (‖χ‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using lp.hasSum_norm (by norm_num) χ

/-- Package a family of geometric components indexed by any clock basis. -/
def stateOfFamily (χ : κ → H) (hs : Summable fun i => ‖χ i‖^2) : ℓ²(κ,H) :=
  ⟨χ,by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hs⟩

omit [InnerProductSpace ℂ H] in
@[simp] theorem stateOfFamily_apply (χ : κ → H) (hs : Summable fun i => ‖χ i‖^2) (i : κ) :
    stateOfFamily χ hs i = χ i := rfl

omit [InnerProductSpace ℂ H] in
theorem stateOfFamily_norm_sq (χ : κ → H) (hs : Summable fun i => ‖χ i‖^2) :
    ‖stateOfFamily χ hs‖^2 = ∑' i, ‖χ i‖^2 :=
  (state_hasSum (stateOfFamily χ hs)).tsum_eq.symm

private theorem summable_slice (χ : ℓ²(κ,H)) (x : H) :
    Summable fun i => ‖⟪χ i,x⟫_ℂ‖^2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_
    ((state_hasSum χ).summable.mul_right (‖x‖^2))
  intro i
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Linear in the geometric test x. The conjugation is on the components
of the joint state. The output gives coordinates in the conjugate clock. -/
def slice (χ : ℓ²(κ,H)) : H →ₗ[ℂ] ℓ²(κ,ℂ) where
  toFun x := stateOfFamily (fun i => ⟪χ i,x⟫_ℂ) (summable_slice χ x)
  map_add' x y := lp.ext (funext fun i => inner_add_right (χ i) x y)
  map_smul' c x := lp.ext (funext fun i => inner_smul_right (χ i) x c)

@[simp] theorem slice_apply (χ : ℓ²(κ,H)) (x : H) (i : κ) :
    slice χ x i = ⟪χ i,x⟫_ℂ := rfl

theorem slice_hasSum (χ : ℓ²(κ,H)) (x : H) :
    HasSum (fun i => ‖⟪χ i,x⟫_ℂ‖^2) (‖slice χ x‖^2) := by
  simpa only [slice_apply] using state_hasSum (slice χ x)

theorem slice_le (χ : ℓ²(κ,H)) (x : H) : ‖slice χ x‖ ≤ ‖χ‖ * ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  apply hasSum_le _ (slice_hasSum χ x) ((state_hasSum χ).mul_right (‖x‖^2))
  intro i
  rw [←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

#print axioms state_hasSum
#print axioms stateOfFamily
#print axioms stateOfFamily_apply
#print axioms stateOfFamily_norm_sq
#print axioms slice
#print axioms slice_apply
#print axioms slice_hasSum
#print axioms slice_le
end ADM.Split.Clock
