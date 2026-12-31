import SliceNeutralPointAverage
import TorusExact

/-! # A circle average as a linear map on smooth periodic fields -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real
open TorusSpace (R Point eval axis avg chart translate eval_translate
  stokes smooth periodic firstMoment d_firstMoment firstMoment_second scalar_of_d_zero
  hasDerivAt_axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick.Infinite.Packet (circle)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3550
set_option maxHeartbeats 1200000
variable {s c a : ℝ} {u : Atlas s c}

/-- Remove an exact derivative in the indicated periodic coordinate. -/
def lineMean (j : I) : R →ₗ[ℝ] R :=
  LinearMap.id - (2*π)⁻¹ • (firstMoment j).comp (chart.d j).toLinearMap

theorem lineMean_eq (j : I) (f : R) :
    lineMean j f = f - (2*π)⁻¹ • firstMoment j (chart.d j f) := rfl

theorem lineMean_d (j : I) (f : R) : lineMean j (chart.d j f) = 0 := by
  rw [lineMean_eq,firstMoment_second,inv_smul_smul₀ Real.two_pi_pos.ne',sub_self]

theorem d_lineMean (j i : I) (f : R) :
    chart.d i (lineMean j f) = lineMean j (chart.d i f) := by
  rw [lineMean_eq,lineMean_eq,map_sub,Derivation.map_smul,d_firstMoment,chart.commute i j]

theorem avg_lineMean (j : I) (f : R) : avg (lineMean j f) = avg f := by
  rw [lineMean_eq,← d_firstMoment,map_sub,map_smul,stokes,smul_zero,sub_zero]

/-- Integration by parts identifies the algebraic elimination map with the
normalized average of translates, including its exact period factor. -/
theorem eval_lineMean (j : I) (f : R) (x : Point) :
    eval x (lineMean j f) = (2*π)⁻¹ * ∫ t in 0..2*π, eval (x + t • axis j) f := by
  let g := fun t : ℝ => eval (x + t • axis j) f
  let dg := fun t : ℝ => t * eval (x + t • axis j) (chart.d j f)
  have h₁ : Continuous g := (smooth f).continuous.comp (by fun_prop)
  have h₂ : Continuous dg :=
    continuous_id.mul ((smooth (chart.d j f)).continuous.comp (by fun_prop))
  have hd (t : ℝ) : HasDerivAt (fun t => t * g t) (g t + dg t) t := by
    simpa only [g,dg,one_mul] using (hasDerivAt_id' t).mul (hasDerivAt_axis j f x t)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*π)
    (fun t _ => hd t) ((h₁.add h₂).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    zero_mul,sub_zero,show g (2*π) = eval x f from periodic f j x] at h
  rw [lineMean_eq,map_sub,map_smul,smul_eq_mul]
  change eval x f - (2*π)⁻¹ * (∫ t in 0..2*π, dg t) = (2*π)⁻¹ * ∫ t in 0..2*π, g t
  rw [sub_eq_iff_eq_add,← mul_add,h,inv_mul_cancel_left₀ Real.two_pi_pos.ne']

theorem lineMean_translate (j : I) (d : Point) (f : R) :
    lineMean j (translate d f) = translate d (lineMean j f) := by
  apply TorusSpace.eval_ext
  intro x
  rw [eval_lineMean,eval_translate,eval_lineMean]
  simp_rw [eval_translate,add_right_comm x _ d]

theorem Equivariant.line (j : I) {q : Labels → R} (he : Equivariant q) :
    Equivariant (fun z => lineMean j (q z)) := by
  intro k t z
  dsimp only
  rw [he k t z,lineMean_translate]

theorem circle_eval (j : I) {q : Labels → R} (he : Equivariant q) (x : Point) :
    circle j (fun z => eval x (q z)) = fun z => eval x (lineMean j (q z)) := by
  funext z
  rw [circle,eval_lineMean]
  simp_rw [he j _ z,eval_translate]

#print axioms eval_lineMean
#print axioms circle_eval
end ADM.Slice.NeutralPoint
