import SplitHistoryADM

/-! # Growth of the number of genuinely occupied clock energies -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
open Moment (CellPoly speed variance)
open Finite (Space embed generator U normalCut realizes)
variable {f : R} {x : Space} (D : ∀ j, ClockAt f j)

open scoped Classical

/-- All labels carrying nonzero probability. Their count can be smaller
than the clock dimension or the number of possible readings. -/
def occupied (x : Space) (j : ℕ) := univ.filter fun i => (D j).P i x ≠ 0

theorem support_bound (hx : ‖x‖ = 1) (j : ℕ) :
    1 ≤ ((occupied D x j).card:ℝ) * (∑ i, (‖(D j).P i x‖^2)^2) := by
  let p (i : Fin (D j).m) := ‖(D j).P i x‖^2
  have h : ∑ i ∈ occupied D x j, p i = 1 := by
    rw [occupied,sum_filter_of_ne]
    · exact ((D j).mass (cut_symmetric f j) x).trans (by rw [hx,one_pow])
    intro i _ hi hh
    exact hi (by simp [p,hh])
  have hc := sum_mul_sq_le_sq_mul_sq (occupied D x j) (fun _ => (1:ℝ)) p
  simp only [one_mul,h,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    (Nat.cast_nonneg _))

theorem participation_ratio (hf : f ≠ 0) (hx : ‖x‖ = 1) :
    Tendsto (fun j => (∑ i, (‖(D j).P i x‖^2)^2)⁻¹) atTop atTop := by
  refine tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨purity D hf hx,Eventually.of_forall fun j => ?_⟩)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (support_bound D hx j)) (Nat.cast_nonneg _)

theorem support_growth (hf : f ≠ 0) (hx : ‖x‖ = 1) :
    Tendsto (fun j => (occupied D x j).card) atTop atTop := by
  apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
  refine tendsto_atTop_mono (fun j => ?_) (participation_ratio D hf hx)
  have hp := support_bound D hx j
  have hs := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hp) (Nat.cast_nonneg _)
  rw [←one_div]
  exact (div_le_iff₀ hs).mpr hp

theorem clock_growth (hf : f ≠ 0) (hx : ‖x‖ = 1) :
    Tendsto (fun j => (D j).m) atTop atTop := by
  refine tendsto_atTop_mono (fun j => ?_) (support_growth D hf hx)
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

#print axioms support_bound
#print axioms participation_ratio
#print axioms support_growth
#print axioms clock_growth

end ADM.Split.Clock
