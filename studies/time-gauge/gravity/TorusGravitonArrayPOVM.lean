import TorusGravitonArrayMarginal
import TorusGravitonArrayPositive

/-! # A joint POVM and arbitrary events in the neutral sector -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.ArrayMeter
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq Positive raw)
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : ι → End} {m : ℕ} {x : Hilbert} {η : ℝ}

variable (hK : ∀ i, IsSelfAdjoint (K i)) (nK : ∀ i, ‖K i‖ ≤ 1)
  (cK : Pairwise (fun i j => Commute (K i) (K j)))

theorem outcome_card (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    Fintype.card (Outcome ι m) = (m+1)^Fintype.card ι := by
  change Fintype.card (ι → Fin (m+1)) = _
  rw [Fintype.card_fun,Fintype.card_fin]

include hK nK cK in
theorem povm (m : ℕ) :
    Sample.IsPOVM (fun k => measurement K m ((Fintype.equivFin (Outcome ι m)).symm k)) := by
  refine ⟨fun _ => selfadjoint hK cK m _,fun _ => positive hK nK cK m _,?_⟩
  exact (Equiv.sum_comp (Fintype.equivFin (Outcome ι m)).symm (measurement K m)).trans (total K m)

omit [DecidableEq ι] in
theorem born (K : ι → End) (m : ℕ) (x : Hilbert) (p : Outcome ι m) :
    prob K m x p = (⟪x,measurement K m p x⟫_ℂ).re := rfl

omit [DecidableEq ι] in
include hK cK in
theorem complex_born (m : ℕ) (x : Hilbert) (p : Outcome ι m) :
    ⟪x,measurement K m p x⟫_ℂ = (prob K m x p : ℂ) := by
  have h : conj ⟪x,measurement K m p x⟫_ℂ = ⟪x,measurement K m p x⟫_ℂ := by
    rw [inner_conj_symm]
    exact (selfadjoint hK cK m p).isSymmetric _ _
  have hi := congrArg Complex.im h
  rw [Complex.conj_im] at hi
  apply Complex.ext
  · exact (born K m x p).symm
  · rw [Complex.ofReal_im]
    linarith

omit [DecidableEq ι] in
include hK nK cK in
theorem prob_nonneg (m : ℕ) (x : Hilbert) (p : Outcome ι m) :
    0 ≤ prob K m x p := positive hK nK cK m p x

theorem prob_sum (K : ι → End) (m : ℕ) (x : Hilbert) :
    ∑ p, prob K m x p = ‖x‖^2 := by
  unfold prob
  rw [← map_sum,total,Sample.ev_one]

omit [DecidableEq ι] in
theorem event_born (K : ι → End) (m : ℕ) (x : Hilbert) (S : Finset (Outcome ι m)) :
    ev x (event K m S) = ∑ p ∈ S, prob K m x p := by
  unfold event
  rw [map_sum]
  rfl

private theorem sum_sa {R : Type} {α : Type*} [Ring R] [StarRing R] (s : Finset α)
    (f : α → R) (h : ∀ i, IsSelfAdjoint (f i)) : IsSelfAdjoint (∑ i ∈ s, f i) := by
  unfold IsSelfAdjoint
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => h i

omit [DecidableEq ι] in
include hK cK in
theorem event_sa (m : ℕ) (S : Finset (Outcome ι m)) : IsSelfAdjoint (event K m S) := by
  exact sum_sa (R:=End) S (measurement K m) (selfadjoint hK cK m)

omit [DecidableEq ι] in
include hK nK cK in
theorem event_mono (x : Hilbert) {S T : Finset (Outcome ι m)} (hs : S ⊆ T) :
    ev x (event K m S) ≤ ev x (event K m T) := by
  rw [event_born,event_born]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => prob_nonneg hK nK cK m x p

include hK nK cK in
theorem event_range (m : ℕ) (x : Hilbert) (S : Finset (Outcome ι m)) :
    ev x (event K m S) ∈ Set.Icc 0 (‖x‖ ^ 2) := by
  constructor
  · rw [event_born]
    exact sum_nonneg fun p _ => prob_nonneg hK nK cK m x p
  · exact (event_mono hK nK cK x (subset_univ S)).trans_eq
      ((event_born K m x univ).trans (prob_sum K m x))

#print axioms outcome_card
#print axioms povm
#print axioms complex_born
#print axioms prob_nonneg
#print axioms prob_sum
#print axioms event_sa
#print axioms event_mono
#print axioms event_range

end ADM.Quantum.Osgood.Pair.ArrayMeter
