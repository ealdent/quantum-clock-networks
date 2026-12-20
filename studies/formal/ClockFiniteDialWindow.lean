import Formal.ClockFiniteDialEstimate

/-!
Combine the phase construction, the support bound and the outward
rounding. The clock window shrinks inversely with the magnitude of the
coupling. No claim of optimality is needed for this certificate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum
theorem cost {a : ℝ} (h : a ≠ 0) :
    |a| * length (gap a) univ ≤ 2498098455880/10^9 := by
  rw [length,mul_sum]
  refine (sum_le_sum (fun p _ => charge h p)).trans_eq ?_
  have z : (∑ x : labels, rounding x.val) = 2498098455880 :=
    (Finset.sum_finset_coe rounding labels).trans bill
  rw [← sum_div,← Nat.cast_sum,z]
  norm_num

theorem window {a : ℝ} (h : a ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A),
      28 ≤ Fintype.card A ∧ Fintype.card A ≤ 745 ∧ Function.Injective R.time ∧
      ∀ k, 0 ≤ R.time k ∧ |a| * R.time k ≤ 2498098455880/10^9 := by
  obtain ⟨A,f,R,r,y,w⟩ := clock_rule h
  exact ⟨A,f,R,by simpa only [Fintype.card_fin] using R.at_least,r,y,
    fun k => ⟨(w k).1,(mul_le_mul_of_nonneg_left (w k).2 (abs_nonneg _)).trans (cost h)⟩⟩

end ClockNetwork.FiniteDial
