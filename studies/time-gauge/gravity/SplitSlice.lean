import SplitSliceMap
import SplitSliceGram

/-! # The Gram trace bound for every unit joint clock state -/
noncomputable section
namespace ADM.Split.Clock
open scoped InnerProductSpace
open Finset
set_option maxHeartbeats 700000

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {κ ι : Type}

/-- Sum the geometry overlap estimate over an arbitrary clock basis.
The total available budget is the squared norm of the joint state. -/
theorem slice_trace [Fintype ι] (χ : ℓ²(κ,H)) (v : ι → H)
    (C : ℝ) (hc : 0 ≤ C) (hr : ∀ i, ∑ j, ‖⟪v i,v j⟫_ℂ‖ ≤ C) :
    (∑ i, ‖slice χ (v i)‖^2) ≤ C * ‖χ‖^2 := by
  have hs : HasSum (fun k => ∑ i, ‖⟪χ k,v i⟫_ℂ‖^2) (∑ i, ‖slice χ (v i)‖^2) :=
    hasSum_sum (fun i _ => slice_hasSum χ (v i))
  exact hasSum_le (fun i => gram_bessel v C hc hr (χ i)) hs ((state_hasSum χ).mul_left C)

theorem slice_slices {χ : ℓ²(κ,H)} (h : ‖χ‖ ≤ 1) : Slices (slice χ) where
  contraction x := (slice_le χ x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  trace _ v C hc hr := (slice_trace χ v C hc hr).trans
    (mul_le_of_le_one_right hc (pow_le_one₀ (norm_nonneg _) h))

theorem slices_of_summable (χ : κ → H) (hs : Summable fun i => ‖χ i‖^2)
    (h : (∑' i, ‖χ i‖^2) ≤ 1) :
    Slices (slice (stateOfFamily χ hs)) := by
  apply slice_slices
  rw [←sq_le_sq₀ (norm_nonneg _) zero_le_one,stateOfFamily_norm_sq,one_pow]
  exact h

/-- Read the slice in any target clock carrying a specified Hilbert basis. -/
def basisSlice (e : HilbertBasis κ ℂ K) (χ : ℓ²(κ,H)) : H →ₗ[ℂ] K :=
  e.repr.symm.toLinearIsometry.toLinearMap.comp (slice χ)

theorem basisSlice_coord (e : HilbertBasis κ ℂ K) (χ : ℓ²(κ,H)) (x : H) (i : κ) :
    ⟪e i,basisSlice e χ x⟫_ℂ = ⟪χ i,x⟫_ℂ := by
  rw [←e.repr_apply_apply]
  change e.repr (e.repr.symm (slice χ x)) i = _
  rw [e.repr.apply_symm_apply,slice_apply]

theorem basisSlice_norm (e : HilbertBasis κ ℂ K) (χ : ℓ²(κ,H)) (x : H) :
    ‖basisSlice e χ x‖ = ‖slice χ x‖ := e.repr.symm.norm_map _

theorem basisSlice_slices (e : HilbertBasis κ ℂ K) {χ : ℓ²(κ,H)} (h : ‖χ‖ ≤ 1) :
    Slices (basisSlice e χ) where
  contraction x := (basisSlice_norm e χ x).trans_le ((slice_slices h).contraction x)
  trace m v C hc hr := by
    simp only [basisSlice_norm]
    exact (slice_slices h).trace m v C hc hr

#print axioms slice_trace
#print axioms slice_slices
#print axioms slices_of_summable
#print axioms basisSlice
#print axioms basisSlice_coord
#print axioms basisSlice_norm
#print axioms basisSlice_slices
end ADM.Split.Clock
