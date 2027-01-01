import TorusQuadraticLettersBase
/-! # Splitting an occupation into its active part and its spectator part -/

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

/-- The two signed slots on each chosen site. -/
def chosenSlot (A : Finset Site) (i : AllMode) : Prop :=
  ∃ j ∈ A, ∃ b : Bool, i = .inr (j,b)

/-- Restriction to the chosen pairs, dropping homogeneous shears. -/
def insideOcc (A : Finset Site) (κ : AllOcc) : AllOcc :=
  κ.filter (chosenSlot A)

/-- Spectator occupation, retaining every homogeneous shear. -/
def outsideOcc (A : Finset Site) (κ : AllOcc) : AllOcc :=
  κ.filter (fun i => ¬ chosenSlot A i)

theorem occ_decompose (A : Finset Site) (κ : AllOcc) :
    insideOcc A κ + outsideOcc A κ = κ :=
  Multiset.filter_add_not (chosenSlot A) κ

theorem insideOcc_inside (h : Inside A μ) : insideOcc A μ = μ :=
  Multiset.filter_eq_self.mpr h

theorem outsideOcc_inside (h : Inside A μ) : outsideOcc A μ = 0 :=
  Multiset.filter_eq_nil.mpr fun i hi => not_not.mpr (h i hi)

theorem insideOcc_agree (h : Inside A ν) :
    insideOcc A κ = ν ↔
      ∀ j ∈ A, ∀ b : Bool, κ.count (.inr (j,b)) = ν.count (.inr (j,b)) := by
  constructor
  · intro he j hj b
    rw [← he]
    exact (Multiset.count_filter_of_pos (p := chosenSlot A)
      ⟨j,hj,b,rfl⟩).symm
  intro he
  apply Multiset.ext.mpr
  intro i
  by_cases hi : chosenSlot A i
  · rw [insideOcc,Multiset.count_filter_of_pos hi]
    obtain ⟨j,hj,b,rfl⟩ := hi
    exact he j hj b
  rw [insideOcc,Multiset.count_filter_of_neg hi]
  exact (Multiset.count_eq_zero_of_notMem (fun hmem => hi (h i hmem))).symm

namespace Letters

abbrev Rest (A : Finset Site) := {κ : AllOcc // ∀ i ∈ κ, ¬ chosenSlot A i}

def rest (A : Finset Site) (κ : AllOcc) : Rest A :=
  ⟨outsideOcc A κ,fun _ hi => (Multiset.mem_filter.mp hi).2⟩

theorem inside_add (h : Inside A μ) (r : Rest A) :
    insideOcc A (μ + r.val) = μ := by
  rw [insideOcc,Multiset.filter_add,Multiset.filter_eq_nil.mpr r.property,add_zero]
  exact insideOcc_inside h

theorem outside_add (h : Inside A μ) (r : Rest A) :
    outsideOcc A (μ + r.val) = r.val := by
  rw [outsideOcc,Multiset.filter_add,Multiset.filter_eq_self.mpr r.property]
  exact (congrArg (· + r.val) (outsideOcc_inside h)).trans (zero_add _)

theorem add_eq (h : Inside A μ) (r : Rest A) (κ : AllOcc) :
    μ + r.val = κ ↔ insideOcc A κ = μ ∧ r = rest A κ := by
  constructor
  · rintro rfl
    exact ⟨inside_add h r,Subtype.ext (outside_add h r).symm⟩
  rintro ⟨hμ,rfl⟩
  rw [← hμ]
  exact occ_decompose A κ

end Letters

#print axioms insideOcc_agree
#print axioms Letters.add_eq

end ADM.Quantum.Osgood.Quadratic
