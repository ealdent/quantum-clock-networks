import ModularTime.Response

/-! Remove the two infinitesimal affine freedoms by fixing two readings.
A linear observation with only constant ambiguity factors this change. -/
namespace ModularTime.Comparison
open ContinuousLinearMap
noncomputable section
variable {J : Type*} {T : J → ℝ} {o p : J}

def basisChange (T : J → ℝ) (o p : J) : (J → ℝ) →L[ℝ] (J → ℝ) :=
  let e : J → ((J → ℝ) →L[ℝ] ℝ) := fun j => proj j
  ContinuousLinearMap.pi fun j =>
    e j - e o - ((T j - T o)/(T p - T o)) • (e p - e o)

theorem shift_free (v : ℝ) (T : J → ℝ) (o p : J) :
    basisChange T o p (fun _ => v) = 0 := by
  funext j
  simp [basisChange]

theorem scale_free (h : T p - T o ≠ 0) : basisChange T o p T = 0 := by
  funext j
  simp [basisChange,div_mul_cancel₀ _ h]

theorem keep_sites {S : J → ℝ} (a : S o = T o) (b : S p = T p) :
    basisChange T o p (S - T) = S - T := by
  funext j
  simp [basisChange,a,b]

theorem factor [Fintype J] (D : (J → ℝ) →L[ℝ] (J → ℂ)) (o p : J)
    (_dc : ∀ a : ℝ, D (fun _ => a) = 0)
    (kills : ∀ v : J → ℝ, D v = 0 → ∀ j, v j = v o) :
    ∃ L : (J → ℂ) →L[ℝ] (J → ℝ), ∀ v : J → ℝ, L (D v) = basisChange T o p v := by
  let A := D.toLinearMap
  let U := LinearMap.range A
  obtain ⟨B,hB⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨C,hC⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let L := B.comp C
  refine ⟨(basisChange T o p).comp L.toContinuousLinearMap,fun v => ?_⟩
  have e : D (L (D v) - v) = 0 := by
    rw [map_sub,sub_eq_zero]
    change A (B (C (U.subtype (A.rangeRestrict v)))) = A v
    rw [show C (U.subtype (A.rangeRestrict v)) = A.rangeRestrict v from
      DFunLike.congr_fun hC (A.rangeRestrict v)]
    exact congrArg Subtype.val (DFunLike.congr_fun hB (A.rangeRestrict v))
  have f : (L (D v) - v) = fun _ => (L (D v) - v) o := funext (kills _ e)
  have b := congrArg (basisChange T o p) f
  rw [map_sub,shift_free,sub_eq_zero] at b
  exact b

end
end ModularTime.Comparison
