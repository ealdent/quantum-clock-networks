import TorusQuadraticImplementCompare
import TorusQuadraticActionLimit
import TorusQuadraticLettersBase

/-! # Just the annihilation matrix elements determine the ray action -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Implement
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open AntiWick (basis basis_left)
open Fluct (Rest seat E)
variable {i : AllMode} {A : Finset Site} {B : Space →L[ℂ] Space}
  {U V : Space ≃ₗᵢ[ℂ] Space}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

open AntiWick.Infinite (neutral)

/-- A full ambient extension gives the strong support notion on the physical
subspace. This includes all five homogeneous slots among the spectators. -/
theorem restriction {P : ↥neutral →L[ℂ] ↥neutral}
    (he : ∀ x : ↥neutral, (P x).val = B x.val)
    (h : ∀ j : AllMode, (∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) → Weak B j) :
    Supported A P := ⟨B,he,fun j hj => (h j hj).fixes⟩

/-- Recover the pullback from weak comparisons on the common regular domain. -/
private theorem pullback {f : Space → Space}
    (h : ∀ y, regular y → ⟪U y,f (U x)⟫_ℂ = ⟪V y,f (V x)⟫_ℂ) :
    U.symm (f (U x)) = V.symm (f (V x)) := by
  apply U.injective
  rw [U.apply_symm_apply]
  refine Action.ext _ fun y hy => ?_
  rw [h _ hy,← V.inner_map_map y (V.symm _),V.apply_symm_apply]

/-- For unitaries preserving the common number domain, comparing only the
annihilation matrix elements suffices. -/
theorem relative_matrix (hu : ∀ x, regular x → regular (U x))
    (hv : ∀ x, regular x → regular (V x))
    (hi : ∀ x, regular x → regular (V.symm x))
    (ha : ∀ x y, regular x → regular y →
      ⟪U y,fullAnnihilate i (U x)⟫_ℂ = ⟪V y,fullAnnihilate i (V x)⟫_ℂ) :
    Weak (asOp (V.symm.trans U)) i := by
  refine relative hu hi (fun x hx => pullback (f:=fullAnnihilate i)
    (fun y hy => ha x y hx hy)) ?_
  intro x hx
  refine pullback (f:=fullCreate i) (fun y hy => ?_)
  rw [fullCreate_pair i (hu _ hy) (hu _ hx),fullCreate_pair i (hv _ hy) (hv _ hx),
    ha y x hy hx]

theorem same_matrix (hu : ∀ x, regular x → regular (U x))
    (hv : ∀ x, regular x → regular (V x))
    (hi : ∀ x, regular x → regular (V.symm x))
    (ha : ∀ i x y, regular x → regular y →
      ⟪U y,fullAnnihilate i (U x)⟫_ℂ = ⟪V y,fullAnnihilate i (V x)⟫_ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • V x := by
  obtain ⟨z,hz,h⟩ := phase_of_weak (U:=V.symm.trans U)
    (fun i => relative_matrix hu hv hi (ha i))
  refine ⟨z,hz,fun x => ?_⟩
  simpa only [LinearIsometryEquiv.trans_apply,V.symm_apply_apply] using h (V x)

#print axioms restriction
#print axioms relative_matrix
#print axioms same_matrix
end ADM.Quantum.Osgood.Quadratic.Implement
