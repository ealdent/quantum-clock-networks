import GowdyPairRotation

/-! # Planar measure preservation of the residual rotation

For nonzero sine, the rotation is three triangular shears. A half-angle
identity covers all remaining cases, including the half turn.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open Real

def rotation (θ : ℝ) (x : ℝ × ℝ) :=
  (cos θ*x.1 + sin θ*x.2, -sin θ*x.1 + cos θ*x.2)

theorem rotation_add (θ φ : ℝ) : rotation (θ+φ) = rotation θ ∘ rotation φ := by
  funext x
  simp only [rotation,Function.comp_apply,cos_add,sin_add]
  apply Prod.ext <;> dsimp <;> ring

theorem rotation_zero : rotation 0 = id := by
  funext x
  simp [rotation]

theorem rotation_radius (θ : ℝ) (x : ℝ × ℝ) :
    (rotation θ x).1^2 + (rotation θ x).2^2 = x.1^2 + x.2^2 := by
  simp only [rotation]
  linear_combination (x.1^2+x.2^2) * sin_sq_add_cos_sq θ

private def lowerShear (r : ℝ) (x : ℝ × ℝ) := (x.1,r*x.1+x.2)
private def upperShear (r : ℝ) (x : ℝ × ℝ) := (r*x.2+x.1,x.2)

private theorem lower_preserve (r : ℝ) :
    MeasurePreserving (lowerShear r) (volume.prod volume) (volume.prod volume) :=
  (MeasurePreserving.id (volume : Measure ℝ)).skew_product
    (g := fun x y => r*x+y) (by unfold Function.uncurry; fun_prop)
    (ae_of_all _ fun x => map_add_left_eq_self _ _)

private theorem upper_preserve (r : ℝ) :
    MeasurePreserving (upperShear r) (volume.prod volume) (volume.prod volume) :=
  Measure.measurePreserving_swap.comp ((lower_preserve r).comp Measure.measurePreserving_swap)

private theorem rotation_regular (θ : ℝ) (h : sin θ ≠ 0) :
    MeasurePreserving (rotation θ) (volume.prod volume) (volume.prod volume) := by
  let r := (cos θ-1)/sin θ
  have he : rotation θ = lowerShear r ∘ upperShear (sin θ) ∘ lowerShear r := by
    funext x
    apply Prod.ext <;> simp only [rotation,lowerShear,upperShear,Function.comp_apply,r]
    · field_simp
      ring
    · field_simp
      linear_combination -x.1 * sin_sq_add_cos_sq θ
  rw [he]
  exact (lower_preserve _).comp ((upper_preserve _).comp (lower_preserve _))

theorem rotation_preserving (θ : ℝ) :
    MeasurePreserving (rotation θ) (volume.prod volume) (volume.prod volume) := by
  by_cases h : sin (θ/2) = 0
  · have he : rotation θ = id := by
      have hc : cos (θ/2)^2 = 1 := by simpa [h] using sin_sq_add_cos_sq (θ/2)
      have hs : sin θ = 0 := by
        conv_lhs => rw [← add_halves θ,sin_add]
        rw [h,zero_mul,mul_zero,add_zero]
      have ho : cos θ = 1 := by
        conv_lhs => rw [← add_halves θ,cos_add]
        rw [h,zero_mul,sub_zero,← sq,hc]
      funext x
      simp [rotation,hs,ho]
    rw [he]
    exact MeasurePreserving.id _
  · rw [← add_halves θ,rotation_add]
    exact (rotation_regular _ h).comp (rotation_regular _ h)

theorem rotation_measurable (θ : ℝ) : Measurable (rotation θ) :=
  (rotation_preserving θ).measurable

#print axioms rotation_radius
#print axioms rotation_preserving
end ADM.Gowdy.Weyl
