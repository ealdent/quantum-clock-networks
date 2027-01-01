import TorusCanonicalGentleSigned
import TorusCanonicalGentlePOVM

/-! # Decoder-controlled reuse of the same finite physical system -/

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

variable [Fintype ι]

/-- The second apparatus and even its number of outcomes may depend on the
complete observed record. No second copy of the input is used in the left law. -/
theorem reuse_energy (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (n : ℕ) {m : Record ι n → ℕ}
    (F : (r : Record ι n) → Fin (m r) → End) (hF : ∀ r, IsPOVM (F r)) :
    ∑ r, ∑ j, |ev (W A r y) (F r j) - Trials.weight (fun i => ‖z i‖^2) r * ev y (F r j)| ≤
      2 * (n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖^2) := by
  choose B hb he using fun r => signed_test (hF r) (W A r y) y
    (Trials.weight (fun i => ‖z i‖^2) r)
  exact (Finset.sum_congr rfl (fun r _ => he r)).le.trans (observed_energy hA hy hz n B hb)

theorem reuse (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (hd : 0 ≤ δ) (he : ∀ i, ‖A i y - z i • y‖ ≤ δ)
    (n : ℕ) {m : Record ι n → ℕ}
    (F : (r : Record ι n) → Fin (m r) → End) (hF : ∀ r, IsPOVM (F r)) :
    ∑ r, ∑ j, |ev (W A r y) (F r j) - Trials.weight (fun i => ‖z i‖^2) r * ev y (F r j)| ≤
      2 * (n:ℝ) * (Fintype.card ι:ℝ) * δ := by
  rw [mul_assoc (2 * (n:ℝ))]
  exact (reuse_energy hA hy hz n F hF).trans
    (mul_le_mul_of_nonneg_left (energy_card hd he) (by positivity))

/-- A selected record set has a preservation estimate only after paying for
its actual probability. The test may be any contraction. -/
theorem conditional (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (S : Finset (Record ι n))
    (hS : 0 < ∑ r ∈ S, ‖W A r y‖^2) {M : End} (hM : ‖M‖ ≤ 1) :
    |(∑ r ∈ S, ev (W A r y) M) / (∑ r ∈ S, ‖W A r y‖^2) - ev y M| ≤
      4 * ((n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖^2)) / (∑ r ∈ S, ‖W A r y‖^2) := by
  let e := index ι n
  let P := instrument hA hz n
  have hs : ∑ i ∈ S.map e.toEmbedding, P.prob y i = ∑ r ∈ S, ‖W A r y‖^2 := by
    rw [Finset.sum_map]
    simp only [P,Pair.Sequence.Instrument.prob,instrument,e,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  have hs' : ∑ i ∈ S.map e.toEmbedding, ev (P.op i y) M = ∑ r ∈ S, ev (W A r y) M := by
    rw [Finset.sum_map]
    simp only [P,instrument,e,Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  rw [← hs,← hs']
  exact (instrument_close hA hz y n).conditional
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hy hM _ (hs.symm ▸ hS)


/-- Comparison for the physical joint POVM itself, keeping the full output pair. -/
theorem joint_variation (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (n : ℕ) {m : Record ι n → ℕ}
    (F : (r : Record ι n) → Fin (m r) → End) (hF : ∀ r, IsPOVM (F r)) :
    ∑ p : Joint m, |ev y (jointEffect A F p) -
        Trials.weight (fun i => ‖z i‖^2) p.1 * ev y (F p.1 p.2)| ≤
      2 * (n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖^2) := by
  rw [Fintype.sum_sigma]
  simp only [joint_born]
  exact reuse_energy hA hy hz n F hF

#print axioms joint_variation

#print axioms reuse_energy
#print axioms reuse
#print axioms conditional
#print axioms followup
#print axioms nonselective

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
