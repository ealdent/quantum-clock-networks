import TorusQuadraticLettersFull
/-! # Spectator commutation and neutral-sector preservation -/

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

namespace Letters
variable {i : AllMode}

private theorem inside_seat (hi : ¬ chosenSlot A i) (k : ℕ) (r : Fluct.Rest i) :
    insideOcc A (seat i k r) = insideOcc A r.val := by
  have hrep : ∀ j ∈ Multiset.replicate k i, ¬chosenSlot A j :=
    fun j hj => (Multiset.mem_replicate.mp hj).2.symm ▸ hi
  rw [insideOcc,seat,Multiset.filter_add,Multiset.filter_eq_nil.mpr hrep,zero_add]
  rfl

private theorem outside_seat (hi : ¬ chosenSlot A i) (k : ℕ) (r : Fluct.Rest i) :
    outsideOcc A (seat i k r) = Multiset.replicate k i + outsideOcc A r.val := by
  have hrep : ∀ j ∈ Multiset.replicate k i, ¬chosenSlot A j :=
    fun j hj => (Multiset.mem_replicate.mp hj).2.symm ▸ hi
  rw [outsideOcc,seat,Multiset.filter_add,Multiset.filter_eq_self.mpr hrep]
  rfl

/-- Every slot outside A commutes with the full operator at every occupation. -/
theorem full_E (ha : Inside A μ) (hb : Inside A ν)
    (hi : ¬ chosenSlot A i) (n m : ℕ) : Commute (full A μ ν) (Fluct.E i n m) := by
  refine Fluct.on_seats i ?_
  intro k r
  have hnot : i ∉ μ + outsideOcc A r.val := by
    intro he
    rcases Multiset.mem_add.mp he with h|h
    · exact hi (ha i h)
    exact r.property (Multiset.mem_filter.mp h).1
  let s : Fluct.Rest i := ⟨μ + outsideOcc A r.val,hnot⟩
  have hr (l : ℕ) : μ + outsideOcc A (seat i l r) = seat i l s := by
    rw [outside_seat hi,add_left_comm]
    rfl
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,E_basis,full_basis _ hb,
    inside_seat hi,hr]
  by_cases hk : k = m
  · rw [if_pos hk,full_basis _ hb,inside_seat hi,hr]
    split
    · rw [E_basis,if_pos hk]
    exact (map_zero _).symm
  rw [if_neg hk,map_zero]
  split
  · rw [E_basis,if_neg hk]
  exact (map_zero _).symm

private theorem momentum_add (μ κ : AllOcc) :
    momentum (μ + κ) = momentum μ + momentum κ := by
  funext j
  simp only [momentum,Multiset.map_add,Multiset.sum_add,Pi.add_apply]

theorem replace_momentum (h : momentum μ = momentum ν) (he : insideOcc A κ = μ) :
    momentum (ν + outsideOcc A κ) = momentum κ := by
  rw [momentum_add,← h,← he,← momentum_add,occ_decompose]

/-- Only equality of the active charges is needed for the ambient transition to
preserve the physical subspace. -/
theorem full_neutral (ha : Inside A μ) (h : momentum μ = momentum ν) {x : Space}
    (hx : x ∈ neutral) : full A μ ν x ∈ neutral := by
  intro κ hκ
  rw [full_coord ha]
  split
  · rename_i he
    exact hx _ ((replace_momentum h he).trans_ne hκ)
  rfl

#print axioms full_E
#print axioms replace_momentum
#print axioms full_neutral
end Letters

end ADM.Quantum.Osgood.Quadratic
