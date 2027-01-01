import SplitOrbitContinuous

/-! # The combined action and a strong group-commutator limit -/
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


/-- A lapse followed in the product by a spatial translation. -/
def act (f : TorusSpace.R) (a : ℝ) : H ≃ₗᵢ[ℂ] H := (U a).trans (R f)

theorem act_apply (f : TorusSpace.R) (a : ℝ) (v : H) : act f a v = R f (U a v) := rfl

theorem act_zero (v : H) : act 0 0 v = v := by rw [act_apply,U_zero,R_zero]

theorem act_mul (f g : TorusSpace.R) (a b : ℝ) (v : H) :
    act f a (act g b v) = act (f + (coords a).lapse g) (a+b) v := by
  rw [act_apply,act_apply,act_apply,covariance,R_add,U_add]

theorem act_covariance (f g : TorusSpace.R) (a : ℝ) (v : H) :
    act f a (R g v) = R ((coords a).lapse g) (act f a v) := by
  rw [act_apply,act_apply,covariance,←R_add,←R_add,add_comm]

theorem act_eq_iff {f g : TorusSpace.R} {a b : ℝ} :
    act f a = act g b ↔ f = g ∧ a = b := by
  constructor
  · intro h
    have e : R ((coords a).lapse 1) = R ((coords b).lapse 1) := by
      apply LinearIsometryEquiv.ext
      intro v
      obtain ⟨w,rfl⟩ := (act f a).surjective v
      rw [←act_covariance,h,←act_covariance]
    have d := congrArg (TorusSpace.eval 0) (R_injective e)
    simp only [Coordinates.lapse,map_one,mul_one,map_pow,Boost.b_fixed] at d
    have he := Real.exp_injective ((show Odd 5 from ⟨2,rfl⟩).pow_injective d)
    subst b
    refine ⟨R_injective ?_,rfl⟩
    apply LinearIsometryEquiv.ext
    intro v
    obtain ⟨w,rfl⟩ := (U a).surjective v
    rw [←act_apply,h,act_apply]
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem lapse_smul (a t : ℝ) (f : TorusSpace.R) :
    (coords a).lapse (t • f) = t • (coords a).lapse f := by
  apply TorusSpace.eval_ext
  intro x
  rw [Boost.lapse_eval,map_smul,map_smul,Boost.lapse_eval,smul_eq_mul,smul_eq_mul]
  ring

theorem commutator (a t : ℝ) (f : TorusSpace.R) (v : H) :
    U a (R (t • f) (U (-a) (R (-(t • f)) v))) =
      R (t • ((coords a).lapse f - f)) v := by
  rw [covariance,←U_add,add_neg_cancel,U_zero,←R_add,lapse_smul,smul_sub,sub_eq_add_neg]

/-- Opposite scalings of the two group parameters recover the ADM lapse rate.
The conclusion only involves bounded unitaries on the section Hilbert space. -/
theorem commutator_limit (f : TorusSpace.R) (v : H) :
    Tendsto (fun t : ℝ => U t (R (t⁻¹ • f) (U (-t) (R (-(t⁻¹ • f)) v))))
      (𝓝[≠] (0 : ℝ)) (𝓝 (R (SplitADM.lapseRate Boost.X f) v)) :=
  (R_rate f v).congr fun t => (commutator t t⁻¹ f v).symm

#print axioms act
#print axioms act_apply
#print axioms act_zero
#print axioms act_mul
#print axioms act_covariance
#print axioms act_eq_iff
#print axioms commutator
#print axioms commutator_limit

end ADM.Split.Finite.GNS.Orbit
