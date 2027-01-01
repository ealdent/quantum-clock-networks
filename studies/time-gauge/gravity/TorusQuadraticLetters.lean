import TorusQuadraticLettersSupport
/-! # Matrix units for active neutral occupations on physical Fock space -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral)
open LatticeCharge (Site)
open AntiWick.Infinite (momentum ket)
open Fluct (E seat seats_cover count_seat E_basis E_adjoint E_coord)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open scoped Classical
variable {A : Finset Site} {μ ν κ : AllOcc}

open Letters (full full_E full_neutral full_basis full_norm full_mul full_adjoint)
open AntiWick.Infinite (ket_unit)

/-- Replace precisely the chosen neutral occupation ν by μ, retaining every
spectator mode. An active mismatch is annihilated. -/
def letter (ha : Inside A μ) (_hb : Inside A ν)
    (hμ : momentum μ = 0) (hν : momentum ν = 0) : ↥neutral →L[ℂ] ↥neutral :=
  ((full A μ ν).comp neutral.subtypeL).codRestrict neutral
    (fun x => full_neutral ha (hμ.trans hν.symm) x.property)

variable (ha : Inside A μ) (hb : Inside A ν) (hμ : momentum μ = 0) (hν : momentum ν = 0)

theorem letter_apply (x : ↥neutral) :
    (letter ha hb hμ hν x).val = full A μ ν x.val := rfl

theorem letter_supported : Supported A (letter ha hb hμ hν) := by
  refine ⟨full A μ ν,letter_apply ha hb hμ hν,fun i hi n m => full_E ha hb ?_ n m⟩
  rintro ⟨j,hj,b,rfl⟩
  exact hi j hj b rfl

/-- This formula includes arbitrarily occupied spectator modes. -/
theorem letter_basis (κ : AllOcc) (hκ : momentum κ = 0) :
    (letter ha hb hμ hν (ket κ hκ)).val =
      if insideOcc A κ = ν then basis AllMode (μ + outsideOcc A κ) else 0 :=
  full_basis μ hb κ

theorem letter_ket : letter ha hb hμ hν (ket ν hν) = ket μ hμ := by
  apply Subtype.ext
  rw [letter_basis,if_pos (insideOcc_inside hb),outsideOcc_inside hb,add_zero]
  rfl

theorem letter_mismatch {κ : AllOcc} (hκ : momentum κ = 0)
    {j : Site} (hj : j ∈ A) {b : Bool} (h : κ.count (.inr (j,b)) ≠ ν.count (.inr (j,b))) :
    letter ha hb hμ hν (ket κ hκ) = 0 := by
  apply Subtype.ext
  rw [letter_basis,if_neg (fun he => h ((insideOcc_agree hb).mp he j hj b))]
  rfl

theorem letter_norm : ‖letter ha hb hμ hν‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    exact (full A μ ν).le_of_opNorm_le (full_norm A μ ν) x.val
  have h := (letter ha hb hμ hν).le_opNorm (ket ν hν)
  rwa [letter_ket,ket_unit,ket_unit,mul_one] at h

theorem letter_adjoint : (letter ha hb hμ hν).adjoint = letter hb ha hν hμ := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,Submodule.coe_inner,Submodule.coe_inner,
    letter_apply,letter_apply,← full_adjoint A μ ν,ContinuousLinearMap.adjoint_inner_right]

theorem letter_mul {τ : AllOcc} (hc : Inside A κ) (hd : Inside A τ)
    (hκ : momentum κ = 0) (hτ : momentum τ = 0) :
    letter ha hb hμ hν * letter hc hd hκ hτ =
      if ν = κ then letter ha hd hμ hτ else 0 := by
  refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
  rw [ContinuousLinearMap.mul_apply,letter_apply,letter_apply,← ContinuousLinearMap.mul_apply,
    full_mul μ hb hc hd]
  split <;> rfl

theorem letter_idem : letter ha ha hμ hμ * letter ha ha hμ hμ = letter ha ha hμ hμ := by
  rw [letter_mul,if_pos rfl]

theorem letter_self : IsSelfAdjoint (letter ha ha hμ hμ) := letter_adjoint ha ha hμ hμ

#print axioms letter_supported
#print axioms letter_basis
#print axioms letter_ket
#print axioms letter_mismatch
#print axioms letter_norm
#print axioms letter_adjoint
#print axioms letter_mul
#print axioms letter_idem
#print axioms letter_self

end ADM.Quantum.Osgood.Quadratic
