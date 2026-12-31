import TorusCanonicalGentlePath

/-! # The output record together with the surviving state -/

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

open Pair.Sequence (Instrument)
variable [Fintype ι]

/-- The indexed instrument has the original ordered Kraus products. -/
def instrument (hA : ∑ i, star (A i) * A i = 1) (hz : ∑ i, ‖z i‖^2 = 1) (n : ℕ) :
    Instrument (Fin (Fintype.card (Record ι n))) where
  op i := W A ((index ι n).symm i)
  amp i := amplitude z ((index ι n).symm i)
  iso x y := by
    refine ((index ι n).symm.sum_comp (fun r => ⟪W A r x, W A r y⟫_ℂ)).trans ?_
    have h (r : Record ι n) : ⟪W A r x,W A r y⟫_ℂ = ⟪x,effect A r y⟫_ℂ := by
      rw [effect,ContinuousLinearMap.mul_apply,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    simp_rw [h]
    rw [← inner_sum,← ContinuousLinearMap.sum_apply,total hA,ContinuousLinearMap.one_apply]
  unit := by
    refine ((index ι n).symm.sum_comp (fun r => ‖amplitude z r‖^2)).trans ?_
    simp_rw [amplitude_sq]
    exact Trials.weight_sum hz n

theorem instrument_close (hA : ∑ i, star (A i) * A i = 1) (hz : ∑ i, ‖z i‖^2 = 1)
    (y : ↥neutral) (n : ℕ) :
    (instrument hA hz n).Close y ((n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖^2)) := by
  unfold Instrument.Close
  refine ((index ι n).symm.sum_comp (fun r => ‖W A r y - amplitude z r • y‖^2)).le.trans ?_
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact path_energy hA hz y n

/-- Observing any record-dependent contraction after the run costs no extra
error for the number of different tests. -/
theorem observed_energy (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (n : ℕ) (B : Record ι n → End) (hb : ∀ r, ‖B r‖ ≤ 1) :
    ∑ r, |ev (W A r y) (B r) - Trials.weight (fun i => ‖z i‖^2) r * ev y (B r)| ≤
      2 * (n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖^2) := by
  have h := (instrument_close hA hz y n).observed
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hy
    (fun i => B ((index ι n).symm i)) (fun i => hb ((index ι n).symm i))
  simp only [Instrument.ideal,instrument,amplitude_sq] at h
  rw [mul_assoc]
  exact ((index ι n).symm.sum_comp (fun r =>
    |ev (W A r y) (B r) - Trials.weight (fun i => ‖z i‖^2) r * ev y (B r)|)).symm.le.trans h

theorem energy_card (hd : 0 ≤ δ) (he : ∀ i, ‖A i y - z i • y‖ ≤ δ) :
    Real.sqrt (∑ i, ‖A i y - z i • y‖^2) ≤ (Fintype.card ι:ℝ) * δ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hk : (Fintype.card ι:ℝ) ≤ (Fintype.card ι:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card ι))
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (he i) 2)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

theorem observed (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (hd : 0 ≤ δ) (he : ∀ i, ‖A i y - z i • y‖ ≤ δ)
    (n : ℕ) (B : Record ι n → End) (hb : ∀ r, ‖B r‖ ≤ 1) :
    ∑ r, |ev (W A r y) (B r) - Trials.weight (fun i => ‖z i‖^2) r * ev y (B r)| ≤
      2 * (n:ℝ) * (Fintype.card ι:ℝ) * δ := by
  rw [mul_assoc (2 * (n:ℝ))]
  exact (observed_energy hA hy hz n B hb).trans
    (mul_le_mul_of_nonneg_left (energy_card hd he) (by positivity))

theorem followup (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (hd : 0 ≤ δ) (he : ∀ i, ‖A i y - z i • y‖ ≤ δ)
    (n : ℕ) (B : Record ι n → End) (hb : ∀ r, ‖B r‖ ≤ 1) :
    |∑ r, ev (W A r y) (B r) - ∑ r, Trials.weight (fun i => ‖z i‖^2) r * ev y (B r)| ≤
      2 * (n:ℝ) * (Fintype.card ι:ℝ) * δ := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (observed hA hy hz hd he n B hb)

theorem nonselective_energy (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (n : ℕ) {M : End} (hM : ‖M‖ ≤ 1) :
    |∑ r : Record ι n, ev (W A r y) M - ev y M| ≤
      2 * (n:ℝ) * Real.sqrt (∑ i, ‖A i y - z i • y‖^2) := by
  have ho := observed_energy hA hy hz n (fun _ => M) (fun _ => hM)
  have h := (Finset.abs_sum_le_sum_abs _ _).trans ho
  rwa [Finset.sum_sub_distrib,← Finset.sum_mul,Trials.weight_sum hz,one_mul] at h

theorem nonselective (hA : ∑ i, star (A i) * A i = 1) (hy : ‖y‖ = 1)
    (hz : ∑ i, ‖z i‖^2 = 1) (hd : 0 ≤ δ) (he : ∀ i, ‖A i y - z i • y‖ ≤ δ)
    (n : ℕ) {M : End} (hM : ‖M‖ ≤ 1) :
    |∑ r : Record ι n, ev (W A r y) M - ev y M| ≤
      2 * (n:ℝ) * (Fintype.card ι:ℝ) * δ := by
  have h := followup hA hy hz hd he n (fun _ => M) (fun _ => hM)
  rwa [← Finset.sum_mul,Trials.weight_sum hz,one_mul] at h

#print axioms instrument_close
#print axioms observed_energy
#print axioms followup
#print axioms nonselective

end ADM.Quantum.Osgood.Quadratic.Canonical.Cascade
