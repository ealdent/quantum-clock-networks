import Formal.ClockChallengeChain

/-!
Count only distinct reference energies with nonzero probability.
The reciprocal atom size has mean exactly this count.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

variable (p : Law I)
def occupiedLevels := p.footprint.filter (fun x => 0 < atom p 0 x)

theorem count :
    ∑ i, p.prob i * (atom p 0 (p.level i))⁻¹ = ((occupiedLevels p).card:ℝ) := by
  have a := integrate p p.footprint (fun x => (atom p 0 x)⁻¹) 0
    (by intro i;simp [Law.footprint])
  simp only [add_zero] at a
  rw [← a]
  calc
    _ = ∑ x ∈ p.footprint, if 0 < atom p 0 x then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro x _
      rcases (atom_nn p 0 x).eq_or_lt with h|h
      · simp [← h]
      rw [if_pos h,mul_inv_cancel₀ h.ne']
    _ = _ := by rw [← sum_filter];simp [occupiedLevels]

theorem count_le : (occupiedLevels p).card ≤ Fintype.card I :=
  (card_filter_le _ _).trans p.small

def typical := ∏ i, atom p 0 (p.level i) ^ (p.prob i)

theorem size : 1 ≤ ((occupiedLevels p).card:ℝ) * typical p := by
  have h := Real.geom_mean_le_arith_mean_weighted univ p.prob
    (fun i => (atom p 0 (p.level i))⁻¹) (fun i _ => p.nonneg i)
    p.total (fun i _ => inv_nonneg.mpr (atom_nn p 0 _))
  rw [count p] at h
  unfold typical
  refine le_trans (le_of_eq (Eq.symm ?_))
    (mul_le_mul_of_nonneg_right h (prod_nonneg fun i _ =>
      Real.rpow_nonneg (atom_nn p 0 _) _))
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  rcases (p.nonneg i).eq_or_lt with a|a
  · simp [← a]
  have q := a.trans_le (contributes p i)
  rw [Real.inv_rpow q.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos q _).ne']

end ClockNetwork.Challenge
