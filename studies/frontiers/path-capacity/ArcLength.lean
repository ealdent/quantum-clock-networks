import Frontiers.path_capacity.extensions.QubitArc

/-! Exact length and information for a complete arc, with a prior on
its two endpoints. Both the pure limit and the constant path are allowed. -/
namespace PathMoments
open Real Matrix SignalInfo SignalRead MeasureTheory Finset PathCode PathQubit
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

def balanced : Measure Interval := tickets ends fair
instance : IsProbabilityMeasure balanced := probability _ fair_pos fair_one

namespace Tilt
variable (A : Tilt)

theorem distance (x y : Interval) (h : x ≤ y) :
    arccos (root (A.path.state x) (A.path.state y)) = A.θ * (y.val-x.val) := by
  let R := A.path.sample ![x,y]
  have e := doubled R 0 1
  change cos (2 * arccos (root (A.path.state x) (A.path.state y))) =
    ⟪lift (A.path.state x),lift (A.path.state y)⟫ at e
  have b := mul_nonneg A.lo (sub_nonneg.mpr (show x.val ≤ y.val from h))
  have c := mul_le_of_le_one_right A.lo
    (show y.val - x.val ≤ 1 by linarith [x.property.1,y.property.2])
  rw [A.inner,show A.a y - A.a x = 2 * (A.θ * (y.val-x.val)) by unfold a;ring] at e
  have u := congrArg Real.arccos e
  have v := root_ge (A.path.state x) (A.path.state y)
  rw [arccos_cos (by linarith [arccos_nonneg (root (A.path.state x) (A.path.state y))])
    (by linarith [arccos_le_pi_div_two.mpr v]),
    arccos_cos (by linarith) (by linarith [A.hi])] at u
  linarith

theorem length : cost (A.path.sample ends) = A.θ := by
  rw [length_two]
  change arccos (root (A.path.state start) (A.path.state finish)) = _
  rw [A.distance start finish (show (0:ℝ) ≤ 1 from zero_le_one)]
  simp [finish,start]

theorem fits : A.path.budget A.θ :=
  A.path.speed A.lo (fun x y h => (A.distance x y h).le)

theorem inputs :
    (∫ t, A.path.entropy t ∂balanced) = ent ((A.h * cos A.θ)^2) ∧
    ∀ x, ent ((A.h * cos A.θ)^2) ≤ A.path.entropy x := by
  have u (x) : A.path.entropy x = ent (height (A.path.state x)^2) :=
    state_entropy (A.path.ps _) (A.path.tr _)
  constructor
  · rw [balanced,integral_tickets ends fair_pos]
    simp only [smul_eq_mul,u,A.low,← Finset.sum_mul,fair_one,one_mul]
  · intro x
    rw [u]
    have h := pow_le_pow_left₀ (mul_nonneg A.hemi (cos_floor A.lo A.hi)) (A.minimum x) 2
    obtain ⟨m,n⟩ := height_range (A.path.ps x) (A.path.tr x)
    have b : height (A.path.state x)^2 ≤ 1 := by nlinarith
    exact ent_strict.monotoneOn ⟨sq_nonneg _,h.trans b⟩ ⟨sq_nonneg _,b⟩ h

theorem information : A.path.information balanced =
    ent (1 - cos A.θ ^ 2 + (A.h * cos A.θ)^2) - ent ((A.h * cos A.θ)^2) := by
  let R := A.path.sample ends
  obtain ⟨u,v⟩ := uniform R A.low
  have s := spread R fair_pos fair_one
  rw [u,pair_value,show cost R = A.θ from A.length] at s
  rw [show height (R.mix fair)^2 = 1-cos A.θ^2+(A.h*cos A.θ)^2 by linarith] at v
  exact (A.path.finite_prior ends fair_pos fair_one).trans v

end Tilt
end
end PathMoments
