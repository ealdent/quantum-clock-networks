import SplitArealClock

/-! # A relational observable recovers the full marked polarization -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

open Gowdy (halfPlane)
variable {φ γ ψ η : Field}

/-- Squared length per unit parameter on the marked z circle at orbit area r. -/
def lengthSq (p t : ℝ) (φ : Field) (x r : ℝ) :=
  scale p t * Real.exp (φ (start p t * r,x))

theorem relational (hp : p ≠ 0) (ht : t ≠ 0) (φ γ : Field) {T : ℝ} (hT : 0 < T)
    (x r : ℝ) (hr : area p t φ γ (T,x) = r) :
    space p t φ γ 3 3 (T,x) = lengthSq p t φ x r := by
  rw [(time_of_area hp ht φ γ hT x r).mp hr]
  rfl

theorem length_one (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) (x : ℝ) :
    lengthSq p t φ x 1 = 1 := by
  have hs := start_pos hp ht
  rw [lengthSq,mul_one,(Gowdy.AxialTrace.initial hs h).phi,Real.exp_log hs,scale_start hp ht]

/-- Differentiation uses only area labels. -/
theorem length_rate (hp : p ≠ 0) (ht : t ≠ 0) (h : Evolved p t a φ γ) (x : ℝ) :
    HasDerivAt (lengthSq p t φ x) (profile p a x) 1 := by
  have hs := start_pos hp ht
  have he := (Gowdy.AxialTrace.time_derivatives hs h x).1
  have hm : HasDerivAt (fun r : ℝ => start p t * r) (start p t) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).const_mul (start p t)
  refine ((he.comp_of_eq 1 hm (mul_one _).symm).exp.const_mul (scale p t)).congr_deriv ?_
  simp only [Function.comp_apply,mul_one,(Gowdy.AxialTrace.initial hs h).phi,Real.exp_log hs,
    div_mul_cancel₀ _ hs.ne',←mul_assoc,scale_start hp ht,one_mul]

theorem determine (hp : p ≠ 0) (ht : t ≠ 0) (ha : Longitudinal a)
    (h : Evolved p t a φ γ) (x : Point) :
    p / 2 * (deriv (lengthSq p t φ (x 0)) 1 - 1) = eval x a := by
  rw [(length_rate hp ht h _).deriv,profile_eval ha]
  field_simp
  ring

#print axioms relational
#print axioms length_one
#print axioms length_rate
#print axioms determine

end ADM.Split.Areal
