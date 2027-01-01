import TorusCanonicalGentle

/-! # A one-time cost for replacing the input of a growing adaptive experiment -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
open scoped Classical InnerProductSpace BigOperators
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open Pair.Sample (ev IsPOVM Positive)
open Trials (Record)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000
variable {ι : Type*} {n : ℕ} {A : ι → End} {y : ↥neutral} {z : ι → ℂ} {δ : ℝ}

variable {v : ↥neutral}

/-- The entire outcome law of a finite POVM, independent of its cardinality. -/
theorem povm_distance {l : ℕ} {F : Fin l → End} (hF : IsPOVM F)
    (hy : ‖y‖ = 1) (hv : ‖v‖ = 1) :
    ∑ j, |ev y (F j) - ev v (F j)| ≤ 2 * ‖y - v‖ := by
  obtain ⟨B,hB,he⟩ := signed_test hF y v 1
  simp only [one_mul] at he
  rw [he]
  exact (Pair.Sequence.ev_diff hB y v).trans_eq (by rw [hy,hv,mul_one, two_mul])

variable [Fintype ι]

/-- Regard the complete adaptive experiment as one POVM, so changing the
input costs nothing extra for the length or the number of possible records. -/
theorem joint_distance (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hv : ‖v‖ = 1) (n : ℕ) {m : Record ι n → ℕ}
    (F : (r : Record ι n) → Fin (m r) → End) (hF : ∀ r, IsPOVM (F r)) :
    ∑ r, ∑ j, |ev (W A r y) (F r j) - ev (W A r v) (F r j)| ≤ 2 * ‖y - v‖ := by
  have h : ∑ p : Joint m, |ev y (jointEffect A F p) - ev v (jointEffect A F p)| ≤
      2 * ‖y - v‖ :=
    ((Fintype.equivFin (Joint m)).symm.sum_comp (fun p =>
      |ev y (jointEffect A F p) - ev v (jointEffect A F p)|)).symm.le.trans
      (povm_distance (joint_povm hA hF) hy hv)
  rw [Fintype.sum_sigma] at h
  simpa only [joint_born] using h

/-- For the ideal reference experiment the first record has a fixed law.
Each follow-up measurement is therefore charged only its corresponding weight. -/
theorem reference_distance (hy : ‖y‖ = 1) (hv : ‖v‖ = 1) (hz : ∑ i, ‖z i‖^2 = 1)
    (n : ℕ) {m : Record ι n → ℕ}
    (F : (r : Record ι n) → Fin (m r) → End) (hF : ∀ r, IsPOVM (F r)) :
    ∑ r, ∑ j, |Trials.weight (fun i => ‖z i‖^2) r * ev y (F r j) -
      Trials.weight (fun i => ‖z i‖^2) r * ev v (F r j)| ≤ 2 * ‖y - v‖ := by
  refine le_trans (b:=∑ r : Record ι n, Trials.weight (fun i => ‖z i‖^2) r * (2 * ‖y - v‖))
    (Finset.sum_le_sum ?_) ?_
  · intro r _
    have hp := Trials.weight_nonneg (fun i => sq_nonneg ‖z i‖) r
    simp_rw [← mul_sub,abs_mul,abs_of_nonneg hp,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (povm_distance (hF r) hy hv) hp
  rw [← Finset.sum_mul,Trials.weight_sum hz,one_mul]

private theorem compare_four (a b c d : ℝ) :
    |a-d| ≤ |b-c| + (|b-a| + |c-d|) := by
  refine (abs_sub_le a b d).trans ?_
  rw [abs_sub_comm a b]
  exact (add_le_add (le_refl _) (abs_sub_le b c d)).trans_eq (by ring)

/-- The approximation is tested only on y. Both the physical run and the
comparison input of every follow-up use v. -/
theorem reuse_near_energy (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hv : ‖v‖ = 1) (hz : ∑ i, ‖z i‖^2 = 1) (n : ℕ) {m : Record ι n → ℕ}
    (F : (r : Record ι n) → Fin (m r) → End) (hF : ∀ r, IsPOVM (F r)) :
    ∑ r, ∑ j, |ev (W A r v) (F r j) - Trials.weight (fun i => ‖z i‖^2) r * ev v (F r j)| ≤
      2 * (n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖^2) + 4 * ‖y - v‖ := by
  refine le_trans (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ =>
    compare_four (ev (W A r v) (F r j)) (ev (W A r y) (F r j))
      (Trials.weight (fun i => ‖z i‖^2) r * ev y (F r j))
      (Trials.weight (fun i => ‖z i‖^2) r * ev v (F r j))) ?_
  simp_rw [Finset.sum_add_distrib]
  exact add_le_add (reuse_energy hA hy hz n F hF)
    ((add_le_add (joint_distance hA hy hv n F hF)
      (reference_distance hy hv hz n F hF)).trans_eq (by ring))

theorem reuse_near (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hv : ‖v‖ = 1) (hz : ∑ i, ‖z i‖^2 = 1) (hd : 0 ≤ δ)
    (he : ∀ i, ‖A i y - z i • y‖ ≤ δ) (n : ℕ) {m : Record ι n → ℕ}
    (F : (r : Record ι n) → Fin (m r) → End) (hF : ∀ r, IsPOVM (F r)) :
    ∑ r, ∑ j, |ev (W A r v) (F r j) - Trials.weight (fun i => ‖z i‖^2) r * ev v (F r j)| ≤
      2 * (n:ℝ) * (Fintype.card ι:ℝ) * δ + 4 * ‖y - v‖ := by
  rw [mul_assoc (2 * (n:ℝ))]
  exact (reuse_near_energy hA hy hv hz n F hF).trans
    (add_le_add (mul_le_mul_of_nonneg_left (energy_card hd he) (by positivity)) (le_refl _))

#print axioms povm_distance
#print axioms joint_distance
#print axioms reference_distance
#print axioms reuse_near_energy
#print axioms reuse_near

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
