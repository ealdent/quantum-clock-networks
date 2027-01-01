import SplitFiber
import SplitBoost
import GowdyHistoryShift

/-! # A direct integral of Gaussian lapse actions over the real boost orbit -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
open Boost (coords)
open ADM.Gowdy
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

abbrev H := Fiber.H

/-- Shifting the orbit coordinate by a sends the old fibre at s−a to s. -/
def U (a : ℝ) : H ≃ₗᵢ[ℂ] H := History.shift a

theorem U_ae (a : ℝ) (v : H) :
    ∀ᵐ s ∂(volume : Measure ℝ), U a v s = v (s-a) := History.shift_ae a v

theorem U_zero (v : H) : U 0 v = v := History.shift_zero v

theorem U_add (a b : ℝ) (v : H) : U (a+b) v = U a (U b v) := History.shift_add a b v

theorem U_joint : Continuous (fun p : ℝ × H => U p.1 p.2) := History.shift_joint

theorem U_strong (v : H) : Continuous (fun a => U a v) :=
  U_joint.comp (continuous_id.prodMk continuous_const)

theorem U_invariant_zero (v : H) (h : ∀ a, U a v = v) : v = 0 :=
  History.shift_invariant_zero v h

theorem continuous_steps (f : TorusSpace.R) (x : K) :
    Continuous (fun s => T ((coords s).lapse f) x) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact strong_of_variance (Boost.variance_continuous f s) x

/-- The inverse label action trivializes the family on the fixed space K. -/
def atFiber (s : ℝ) (f : TorusSpace.R) : K ≃ₗᵢ[ℂ] K := T ((coords (-s)).lapse f)

theorem fiber_strong (f : TorusSpace.R) : Fiber.Strong (fun s => atFiber s f) :=
  fun x => (continuous_steps f x).comp continuous_neg

def R (f : TorusSpace.R) : H ≃ₗᵢ[ℂ] H :=
  Fiber.act (fun s => atFiber s f) (fiber_strong f)

theorem R_ae (f : TorusSpace.R) (v : H) :
    ∀ᵐ s ∂(volume : Measure ℝ), R f v s = atFiber s f (v s) :=
  Fiber.act_ae _ _ _

theorem R_zero (v : H) : R 0 v = v := by
  refine Fiber.act_id _ (fiber_strong 0) (fun s x => ?_) v
  rw [atFiber,Coordinates.lapse,map_zero,mul_zero,T_zero]

theorem R_add (f g : TorusSpace.R) (v : H) : R (f+g) v = R f (R g v) := by
  refine Fiber.act_comp (fiber_strong f) (fiber_strong g) (fiber_strong (f+g))
    (fun s x => ?_) v
  simp only [atFiber,Coordinates.lapse,map_add,mul_add,T_add]

theorem R_injective : Function.Injective R := by
  intro f g e
  have h := congrFun (Fiber.act_injective (fiber_strong f) (fiber_strong g) e) 0
  simp only [atFiber,neg_zero,Boost.lapse_zero] at h
  exact T_injective h

/-- Covariance holds on L² classes with no simultaneous choice of representatives. -/
theorem covariance (a : ℝ) (f : TorusSpace.R) (v : H) :
    U a (R f v) = R ((coords a).lapse f) (U a v) := by
  apply Lp.ext
  filter_upwards [U_ae a (R f v),R_ae ((coords a).lapse f) (U a v),U_ae a v,
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae (R_ae f v)]
    with s ht hr hu hf
  rw [ht,hr,hu,hf,atFiber,atFiber,←Boost.lapse_add,show -(s-a) = -s+a by ring]

theorem U_injective : Function.Injective U := by
  intro a b e
  have h : R ((coords a).lapse 1) = R ((coords b).lapse 1) := by
    apply LinearIsometryEquiv.ext
    intro v
    obtain ⟨w,rfl⟩ := (U a).surjective v
    rw [←covariance,e,←covariance]
  have d := congrArg (TorusSpace.eval 0) (R_injective h)
  simp only [Coordinates.lapse,map_one,mul_one,map_pow,Boost.b_fixed] at d
  exact Real.exp_injective ((show Odd 5 from ⟨2,rfl⟩).pow_injective d)

#print axioms H
#print axioms U
#print axioms U_ae
#print axioms U_zero
#print axioms U_add
#print axioms U_joint
#print axioms U_strong
#print axioms U_invariant_zero
#print axioms continuous_steps
#print axioms atFiber
#print axioms fiber_strong
#print axioms R
#print axioms R_ae
#print axioms R_zero
#print axioms R_add
#print axioms R_injective
#print axioms covariance
#print axioms U_injective

end ADM.Split.Finite.GNS.Orbit
