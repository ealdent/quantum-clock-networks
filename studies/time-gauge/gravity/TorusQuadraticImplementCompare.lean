import TorusQuadraticImplementPhase

/-! # Uniqueness of an implementer from its Heisenberg action -/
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

/-- Test the action of a candidate against kets. The reference needs sufficiently
many regular preimages. No domain property on the candidate is used here. -/
theorem weak_compare (hv : ∀ μ, regular (V.symm (ket μ)))
    (ha : ∀ μ x, regular x →
      ⟪fullCreate i (ket μ),B x⟫_ℂ =
        ⟪ket μ,B (V.symm (fullAnnihilate i (V x)))⟫_ℂ)
    (hc : ∀ μ x, regular x →
      ⟪fullAnnihilate i (ket μ),B x⟫_ℂ =
        ⟪ket μ,B (V.symm (fullCreate i (V x)))⟫_ℂ) :
    Weak (B.comp (asOp V.symm)) i := by
  constructor
  · intro μ ν
    simpa only [V.apply_symm_apply] using ha μ _ (hv ν)
  · intro μ ν
    simpa only [V.apply_symm_apply] using hc μ _ (hv ν)

/-- A bounded weak implementation of the same transformation is a scalar
multiple of the reference on the entire Hilbert space. -/
theorem same_weak (hv : ∀ μ, regular (V.symm (ket μ)))
    (ha : ∀ i μ x, regular x →
      ⟪fullCreate i (ket μ),B x⟫_ℂ =
        ⟪ket μ,B (V.symm (fullAnnihilate i (V x)))⟫_ℂ)
    (hc : ∀ i μ x, regular x →
      ⟪fullAnnihilate i (ket μ),B x⟫_ℂ =
        ⟪ket μ,B (V.symm (fullCreate i (V x)))⟫_ℂ) :
    ∃ z : ℂ, ∀ x : Space, B x = z • V x := by
  have hw := fun i => weak_compare hv (ha i) (hc i)
  refine ⟨⟪ket 0,B (V.symm (ket 0))⟫_ℂ,fun x => ?_⟩
  have hh := scalar hw (V x)
  rw [ContinuousLinearMap.comp_apply,show asOp V.symm (V x) = x from V.symm_apply_apply x] at hh
  exact hh

/-- The two pullbacks can be compared one mode at a time. This also gives
support for the relative unitary when they agree only outside a finite set. -/
theorem relative (hu : ∀ x, regular x → regular (U x))
    (hv : ∀ x, regular x → regular (V.symm x))
    (ha : ∀ x, regular x → U.symm (fullAnnihilate i (U x)) = V.symm (fullAnnihilate i (V x)))
    (hc : ∀ x, regular x → U.symm (fullCreate i (U x)) = V.symm (fullCreate i (V x))) :
    Weak (asOp (V.symm.trans U)) i := by
  refine weak_compare (B:=asOp U) (V:=V) (fun μ => hv _ (regular_basis μ)) ?_ ?_
  · intro μ x hx
    obtain ⟨C,hC⟩ := hu x hx
    change ⟪_,U x⟫_ℂ = ⟪_,U _⟫_ℂ
    rw [adjoint_on i (ket_bound μ) hC,← ha x hx,U.apply_symm_apply]
  · intro μ x hx
    obtain ⟨C,hC⟩ := hu x hx
    change ⟪_,U x⟫_ℂ = ⟪_,U _⟫_ℂ
    rw [adjoint_on' i (ket_bound μ) hC,← hc x hx,U.apply_symm_apply]

/-- No condition on the domain of the inverse of the candidate. -/
theorem same_action (hu : ∀ x, regular x → regular (U x))
    (hv : ∀ x, regular x → regular (V.symm x))
    (ha : ∀ i x, regular x → U.symm (fullAnnihilate i (U x)) = V.symm (fullAnnihilate i (V x)))
    (hc : ∀ i x, regular x → U.symm (fullCreate i (U x)) = V.symm (fullCreate i (V x))) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • V x := by
  obtain ⟨z,hz,h⟩ := phase_of_weak (U:=V.symm.trans U) (fun i => relative hu hv (ha i) (hc i))
  refine ⟨z,hz,fun x => ?_⟩
  simpa only [LinearIsometryEquiv.trans_apply,V.symm_apply_apply] using h (V x)

theorem same_rows (an cr : AllMode → Space → Space)
    (hu : ∀ x, regular x → regular (U x))
    (hv : ∀ x, regular x → regular (V.symm x))
    (hua : ∀ i x, regular x → fullAnnihilate i (U x) = U (an i x))
    (huc : ∀ i x, regular x → fullCreate i (U x) = U (cr i x))
    (hva : ∀ i x, regular x → fullAnnihilate i (V x) = V (an i x))
    (hvc : ∀ i x, regular x → fullCreate i (V x) = V (cr i x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • V x := by
  refine same_action hu hv ?_ ?_
  · intro i x hx
    rw [hua i x hx,hva i x hx,U.symm_apply_apply,V.symm_apply_apply]
  · intro i x hx
    rw [huc i x hx,hvc i x hx,U.symm_apply_apply,V.symm_apply_apply]

#print axioms same_weak
#print axioms relative
#print axioms same_action
#print axioms same_rows
end ADM.Quantum.Osgood.Quadratic.Implement
