import TorusGravitonArrayBase

/-! # Compatibility gives positive effects, also for repeated observables -/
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

section
omit [Fintype ι] [DecidableEq ι]

private theorem all_commute (cK : Pairwise (fun i j => Commute (K i) (K j))) (i j : ι) :
    Commute (K i) (K j) := by
  by_cases h : i = j
  · rw [h]
  exact cK h

private theorem word_commute (cK : Pairwise (fun i j => Commute (K i) (K j)))
    (m : ℕ) (p : Outcome ι m) (i : ι) (s : List ι) :
    Commute (word s (fun j => Sample.measurement (K j) m (p j))) (K i) := by
  induction s with
  | nil => exact Commute.one_left _
  | cons j s ih =>
    rw [word_cons]
    exact (Joint.commute_first (all_commute cK j i) m (p j)).mul_left ih

private theorem one_sa {R : Type} [Ring R] [StarRing R] : IsSelfAdjoint (1:R) :=
  star_one R

private theorem product_sa {R : Type} [Ring R] [StarRing R] {A B : R}
    (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B) (hc : Commute A B) : IsSelfAdjoint (A*B) := by
  unfold IsSelfAdjoint
  rw [star_mul,show star A = A from ha,show star B = B from hb,hc.eq]

private theorem word_sa (hK : ∀ i, IsSelfAdjoint (K i))
    (cK : Pairwise (fun i j => Commute (K i) (K j)))
    (m : ℕ) (p : Outcome ι m) (s : List ι) :
    IsSelfAdjoint (word s (fun j => Sample.measurement (K j) m (p j))) := by
  induction s with
  | nil => rw [word_nil]; exact one_sa (R:=End)
  | cons i s ih =>
    rw [word_cons]
    exact product_sa (R:=End) (Sample.effect_sa (hK i) m _) ih
      (Joint.effect_comm (word_commute cK m p i s) _ _).symm

private theorem word_positive (hK : ∀ i, IsSelfAdjoint (K i)) (nK : ∀ i, ‖K i‖ ≤ 1)
    (cK : Pairwise (fun i j => Commute (K i) (K j)))
    (m : ℕ) (p : Outcome ι m) (s : List ι) :
    Positive (word s (fun j => Sample.measurement (K j) m (p j))) := by
  induction s with
  | nil =>
    intro x
    rw [word_nil,Sample.ev_one]
    exact sq_nonneg _
  | cons i s ih =>
    have hc := word_commute cK m p i s
    rw [word_cons,Sample.measurement,← (Joint.effect_comm hc m (p i).val).eq]
    exact Joint.positive_effect ih (hK i) (nK i) hc _ _

end

omit [DecidableEq ι] in
theorem selfadjoint (hK : ∀ i, IsSelfAdjoint (K i))
    (cK : Pairwise (fun i j => Commute (K i) (K j))) (m : ℕ) (p : Outcome ι m) :
    IsSelfAdjoint (measurement K m p) := word_sa hK cK m p _

omit [DecidableEq ι] in
theorem positive (hK : ∀ i, IsSelfAdjoint (K i)) (nK : ∀ i, ‖K i‖ ≤ 1)
    (cK : Pairwise (fun i j => Commute (K i) (K j))) (m : ℕ) (p : Outcome ι m) :
    Positive (measurement K m p) := word_positive hK nK cK m p _

#print axioms selfadjoint
#print axioms positive

end ADM.Quantum.Osgood.Pair.ArrayMeter
