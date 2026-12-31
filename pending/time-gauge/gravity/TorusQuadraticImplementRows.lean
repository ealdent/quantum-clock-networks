import TorusQuadraticImplementMatrix
import TorusQuadraticActionTransfer
import TorusQuadraticActionOutside

/-! # The finite active Bogoliubov rows and their spectators -/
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
open Action (transferA transferB)
open Pair (gain)
variable {s c r t : ℝ}

/-- One annihilation row at each slot. The active rows refer to the
given ordered pair of times. On the complement, including the shear
modes, no operation is requested. -/
structure Rows (s c : ℝ) (A : Finset Site) (r t : ℝ) (U : Space ≃ₗᵢ[ℂ] Space) : Prop where
  preserves : ∀ x, regular x → regular (U x)
  active : ∀ i ∈ A, ∀ (b : Bool) x, regular x →
    fullAnnihilate (.inr (i,b)) (U x) = U
      (transferA (gain s c i) r t • fullAnnihilate (.inr (i,b)) x +
       transferB (gain s c i) r t • fullCreate (.inr (i,!b)) x)
  outside : ∀ j : AllMode, (∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) →
    ∀ x, regular x → fullAnnihilate j (U x) = U (fullAnnihilate j x)

theorem Rows.agree (hu : Rows s c A r t U) (hv : Rows s c A r t V)
    (i : AllMode) (x y : Space) (hx : regular x) :
    ⟪U y,fullAnnihilate i (U x)⟫_ℂ = ⟪V y,fullAnnihilate i (V x)⟫_ℂ := by
  by_cases h : ∀ j ∈ A, ∀ b : Bool, i ≠ .inr (j,b)
  · rw [hu.outside i h _ hx,hv.outside i h _ hx,U.inner_map_map,V.inner_map_map]
  push_neg at h
  obtain ⟨j,hj,b,rfl⟩ := h
  rw [hu.active j hj b _ hx,hv.active j hj b _ hx,U.inner_map_map,V.inner_map_map]

theorem Rows.unique (hu : Rows s c A r t U) (hv : Rows s c A r t V)
    (hi : ∀ x, regular x → regular (V.symm x)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Space, U x = z • V x :=
  same_matrix hu.preserves hv.preserves hi (fun i x y hx _ => hu.agree hv i x y hx)

/-- The Galerkin limit commutes with the complete spectator matrix
algebras, for every pair of times and arbitrary real parameters. -/
theorem propagate_fixes (s c : ℝ) (A : Finset Site) (r t : ℝ) (j : AllMode)
    (hj : ∀ i ∈ A, ∀ b : Bool, j ≠ .inr (i,b)) :
    SlotAlgebra.fixes (asOp (propagate s c A r t)) j :=
  fixes_of_actions (B:=asOp (propagate s c A r t))
    (fun _ => propagate_preserves_regular _ _ _ _ _)
    (fun _ => propagate_annihilate_outside _ _ _ _ _ _ hj)
    (fun _ => propagate_create_outside _ _ _ _ _ _ hj)

theorem physical_supported (s c : ℝ) (A : Finset Site) (r t : ℝ) :
    Supported A (physicalU s c A r t).toContinuousLinearEquiv.toContinuousLinearMap :=
  ⟨asOp (propagate s c A r t),fun _ => rfl,propagate_fixes s c A r t⟩

#print axioms Rows.unique
#print axioms propagate_fixes
#print axioms physical_supported
end ADM.Quantum.Osgood.Quadratic.Implement
