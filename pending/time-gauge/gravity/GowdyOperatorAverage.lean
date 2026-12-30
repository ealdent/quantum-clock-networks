import GowdyPhysicalFixed

/-!
# Averaging the residual compact spatial translation group
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

/-- Unnormalized integral, used to keep the graph and test its orthogonal complement. -/
def average (v : Sector) := ∫ θ in (0:ℝ)..2*Real.pi, shift θ v

theorem shifted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : Continuous f) (hp : Function.Periodic f t) (a : ℝ) :
    (∫ x in (0:ℝ)..t, f (a+x)) = ∫ x in (0:ℝ)..t, f x := by
  have h : (∫ x in t..a+t, f x) = ∫ x in (0:ℝ)..a, f x := by
    have e := intervalIntegral.integral_comp_add_right f (a := 0) (b := a) t
    simp only [hp _,zero_add] at e
    exact e.symm
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  apply add_left_cancel (a := ∫ x in (0:ℝ)..a, f x)
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a (a+t)),
    add_comm (∫ x in (0:ℝ)..a, f x) (∫ x in (0:ℝ)..t, f x),←h]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 t) (hf.intervalIntegrable t (a+t))).symm

theorem average_fixed (v : Sector) : average v ∈ fixed := by
  intro a
  let S := (shift a).toContinuousLinearEquiv.toContinuousLinearMap
  change S (∫ θ in (0:ℝ)..2*Real.pi, shift θ v) = _
  rw [← S.intervalIntegral_comp_comm ((shift_continuous v).intervalIntegrable _ _)]
  change (∫ θ in (0:ℝ)..2*Real.pi, shift a (shift θ v)) = _
  simp only [←shift_add]
  exact shifted_integral (shift_continuous v) (fun x => congrArg (fun U => U v)
    (shift_periodic x)) a

def projected (v : Sector) : fixed := ⟨average v,average_fixed v⟩

theorem inner_projected (x : fixed) (v : Sector) :
    ⟪x,projected v⟫_ℂ = ((2 * Real.pi : ℝ):ℂ) * ⟪x.val,v⟫_ℂ := by
  have h (θ : ℝ) : ⟪x.val,shift θ v⟫_ℂ = ⟪x.val,v⟫_ℂ := by
    have e := (shift θ).inner_map_map x.val v
    rw [x.property θ] at e
    exact e
  change (innerSL ℂ x.val) (∫ θ in (0:ℝ)..2*Real.pi, shift θ v) = _
  rw [←(innerSL ℂ x.val).intervalIntegral_comp_comm ((shift_continuous v).intervalIntegrable _ _)]
  change (∫ θ in (0:ℝ)..2*Real.pi, ⟪x.val,shift θ v⟫_ℂ) = _
  simp only [h,intervalIntegral.integral_const,sub_zero,Complex.real_smul]

/-- The two integrals are synchronized. This uses closedness in the product
topology and requires no boundedness of the operator. -/
theorem average_preserves (G : Submodule ℂ (Sector × Sector))
    (hc : IsClosed (G : Set (Sector × Sector))) {v w : Sector}
    (h : ∀ θ : ℝ, (shift θ v,shift θ w) ∈ G) : (average v,average w) ∈ G := by
  letI : CompleteSpace G := hc.completeSpace_coe
  let f : ℝ → G := fun θ => ⟨(shift θ v,shift θ w),h θ⟩
  have hf : Continuous f := ((shift_continuous v).prodMk (shift_continuous w)).subtype_mk _
  have hi : IntervalIntegrable f volume 0 (2*Real.pi) := hf.intervalIntegrable _ _
  let L := (ContinuousLinearMap.fst ℂ Sector Sector).comp G.subtypeL
  let M := (ContinuousLinearMap.snd ℂ Sector Sector).comp G.subtypeL
  let y := ∫ θ in (0:ℝ)..2*Real.pi, f θ
  have he : (average v,average w) = y.val :=
    Prod.ext (L.intervalIntegral_comp_comm hi) (M.intervalIntegral_comp_comm hi)
  exact he.symm ▸ y.property

#print axioms shifted_integral
#print axioms average_fixed
#print axioms inner_projected
#print axioms average_preserves
end ADM.Gowdy.Operator
