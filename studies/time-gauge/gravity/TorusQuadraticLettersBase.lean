import TorusFluctUnitBase
/-! # Support on selected traveling wave pairs -/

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

/-- A physical operation admitting an ambient extension that does not touch any
spectator matrix unit, including all homogeneous shear slots. -/
def Supported (A : Finset Site) (P : ↥neutral →L[ℂ] ↥neutral) : Prop :=
  ∃ F : Space →L[ℂ] Space, (∀ x : ↥neutral, (P x).val = F x.val) ∧
    ∀ i : AllMode, (∀ j ∈ A, ∀ b : Bool, i ≠ .inr (j,b)) →
      ∀ n m : ℕ, Commute F (Fluct.E i n m)

/-- Occupations involving only the signed traveling modes of the selected sites. -/
def Inside (A : Finset Site) (μ : AllOcc) : Prop :=
  ∀ i ∈ μ, ∃ j ∈ A, ∃ b : Bool, i = .inr (j,b)

#print axioms Supported
#print axioms Inside

end ADM.Quantum.Osgood.Quadratic
