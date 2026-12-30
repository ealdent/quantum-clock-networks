import GravStationaryNormal

/-! # Joint amplitudes at each gravitational value -/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open Polynomial HalfFock.Variance

variable (u : Interaction) (r : Critical u) (w : ℝ)

def physical : Test u →ₗ[ℂ] ℂ[X] := poly.comp (surface u r w)

theorem physical_at (p : Test u) : physical u r w p = poly (surface u r w p) := rfl

theorem physical_lift (n : ℕ) (p : Stationary.Test u) :
    physical u r w (lift u n p) = (w : ℂ)^n • Stationary.physical u r p := by
  rw [physical_at,surface_lift,map_smul,Stationary.physical_at]

theorem physical_old (p : Stationary.Test u) :
    physical u r w (lift u 0 p) = Stationary.physical u r p := by
  rw [physical_lift,pow_zero,one_smul]

theorem physical_theta (p : Test u) : physical u r w (theta u p) = (w : ℂ) • physical u r w p := by
  rw [physical_at,surface_theta,map_smul,physical_at]

theorem physical_scalar (p : P) : physical u r w (scalarSection u p) = poly p := by
  rw [physical_at,scalar_right]

theorem physical_unit : physical u r w (start _) = 1 := by
  rw [physical_at,surface_start,poly_one]

theorem physical_joint : Joint u r (physical u r w) := by
  constructor
  · intro N p
    rw [physical_at,normal_zero,map_zero]
  · intro X p
    rw [physical_at,spatial_at,poly_D]

theorem physical_structure (N M : R) (p : Test u) :
    physical u r w (structureOp u N M p) = 0 :=
  (physical_joint u r w).1.structure_zero N M p

theorem physical_surj : Function.Surjective (physical u r w) := by
  intro p
  obtain ⟨q,rfl⟩ := Stationary.physical_surj u r p
  exact ⟨_,physical_old u r w q⟩

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem ext_lift {J K : Test u →ₗ[ℂ] E}
    (he : ∀ n q, J (lift u n q) = K (lift u n q)) : J = K := by
  apply LinearMap.ext
  refine lift_induction u (fun p => J p = K p) he ?_ ?_
  · intro p q x y
    rw [map_add,map_add,x,y]
  · intro c p x
    rw [map_smul,map_smul,x]

theorem old_factor {J : Test u →ₗ[ℂ] E} (h : Joint u r J) (n : ℕ) :
    ∃! F : ℂ[X] →ₗ[ℂ] E, F.comp (Stationary.physical u r) = J.comp (lift u n) :=
  Stationary.joint_factor u r (old_joint u r h n)

theorem factor_at {J : Test u →ₗ[ℂ] E} (h : Joint u r J)
    (he : ∀ p, J (theta u p) = (w:ℂ) • J p) :
    ∃! F : ℂ[X] →ₗ[ℂ] E, F.comp (physical u r w) = J := by
  obtain ⟨F,e,_⟩ := old_factor u r h 0
  have eq : F.comp (physical u r w) = J := by
    apply ext_lift u
    intro n p
    induction n with
    | zero =>
      rw [LinearMap.comp_apply,physical_old]
      exact LinearMap.congr_fun e p
    | succ n ih =>
      rw [lift_succ,LinearMap.comp_apply,physical_theta,map_smul,he]
      exact congrArg ((w:ℂ) • ·) ih
  exact ⟨F,eq,fun G hg => by
    apply LinearMap.ext
    intro p
    obtain ⟨q,rfl⟩ := physical_surj u r w p
    exact LinearMap.congr_fun (hg.trans eq.symm) q⟩

#print axioms physical_lift
#print axioms physical_theta
#print axioms physical_joint
#print axioms physical_structure
#print axioms old_factor
#print axioms factor_at
end ADM.Quantum.GravStationary
