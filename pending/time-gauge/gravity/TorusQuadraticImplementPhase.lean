import TorusQuadraticImplementSlot
import TorusQuadraticActionBase

/-! # Irreducibility of the ambient ladder representation -/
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

/-- Irreducibility uses no domain condition on the bounded operator. -/
theorem scalar (h : ∀ i, Weak B i) (x : Space) :
    B x = ⟪ket 0,B (ket 0)⟫_ℂ • x := by
  let L : Space →L[ℂ] Space := (innerSL ℂ (ket 0)).smulRight x
  have he : Commute B L := SlotAlgebra.commute (fun _ => True)
    (fun i _ => (h i).fixes) (fun _ hi => False.elim (hi trivial))
  have hx := DFunLike.congr_fun he.eq (ket 0)
  change B (⟪ket 0,ket 0⟫_ℂ • x) = ⟪ket 0,B (ket 0)⟫_ℂ • x at hx
  rwa [show ⟪ket 0,ket 0⟫_ℂ = 1 from by
    rw [ket,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_pos rfl],one_smul] at hx

abbrev asOp (U : Space ≃ₗᵢ[ℂ] Space) : Space →L[ℂ] Space :=
  U.toLinearIsometry.toContinuousLinearMap

theorem phase_of_weak (h : ∀ i, Weak (asOp U) i) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • x := by
  refine ⟨_,?_,scalar h⟩
  have hz := congrArg norm (scalar h (ket 0))
  rw [norm_smul,show ‖asOp U (ket 0)‖ = ‖ket 0‖ from U.norm_map _,
    ket,(basis AllMode).orthonormal.1,mul_one] at hz
  exact hz.symm

/-- Only regularity of the image of each ket matters. -/
theorem weak_of_kets (hB : ∀ μ, regular (B (ket μ)))
    (ha : ∀ μ, fullAnnihilate i (B (ket μ)) = B (fullAnnihilate i (ket μ)))
    (hc : ∀ μ, fullCreate i (B (ket μ)) = B (fullCreate i (ket μ))) : Weak B i := by
  constructor
  · intro μ ν
    obtain ⟨C,hC⟩ := hB ν
    rw [adjoint_on i (ket_bound μ) hC,ha]
  · intro μ ν
    obtain ⟨C,hC⟩ := hB ν
    rw [adjoint_on' i (ket_bound μ) hC,hc]

theorem weak_of_actions (hB : ∀ x, regular x → regular (B x))
    (ha : ∀ x, regular x → fullAnnihilate i (B x) = B (fullAnnihilate i x))
    (hc : ∀ x, regular x → fullCreate i (B x) = B (fullCreate i x)) : Weak B i :=
  weak_of_kets (fun μ => hB _ (regular_basis μ)) (fun μ => ha _ (regular_basis μ))
    (fun μ => hc _ (regular_basis μ))

theorem fixes_of_actions (hB : ∀ x, regular x → regular (B x))
    (ha : ∀ x, regular x → fullAnnihilate i (B x) = B (fullAnnihilate i x))
    (hc : ∀ x, regular x → fullCreate i (B x) = B (fullCreate i x)) :
    ∀ n m, Commute B (Fluct.E i n m) :=
  (weak_of_actions hB ha hc).fixes

/-- A unitary implementing the trivial canonical transformation is a phase. -/
theorem phase (hu : ∀ x, regular x → regular (U x))
    (ha : ∀ i x, regular x → fullAnnihilate i (U x) = U (fullAnnihilate i x))
    (hc : ∀ i x, regular x → fullCreate i (U x) = U (fullCreate i x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • x :=
  phase_of_weak fun i => weak_of_actions (B:=asOp U) hu (ha i) (hc i)

#print axioms scalar
#print axioms phase_of_weak
#print axioms fixes_of_actions
#print axioms phase
end ADM.Quantum.Osgood.Quadratic.Implement
