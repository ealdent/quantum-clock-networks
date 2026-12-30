import TorusSectorSigns

/-! # Moving from bounded errors to charge probabilities in both directions -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable {S : Finset Site} {j : I} {q η δ : ℝ}

theorem cost_small (hx : ‖x‖ = 1) (hd : 0 ≤ δ) (ht : Concentrated S j q δ η h x) :
    mean x (cost S j q h) ≤ δ + η := by
  classical
  refine le_of_tendsto' (mean_hasSum x (cost_in S j q h)) (fun E => ?_)
  let U := E.filter fun μ => δ ≤ |outside S j (h,μ) - q|
  have he := ht U (fun μ hm => (Finset.mem_filter.mp hm).2)
  have hm := ((total hx).summable.sum_le_tsum E (fun _ _ => sq_nonneg _)).trans_eq
    (total hx).tsum_eq
  refine le_trans ?_ (add_le_add ((mul_le_of_le_one_left hd hm) :
    (∑ μ ∈ E, ‖x.val μ‖^2) * δ ≤ δ) he)
  dsimp only [U]
  rw [Finset.sum_mul,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun μ _ => ?_)
  split
  · exact (mul_le_of_le_one_right (sq_nonneg _) (cost_in S j q h μ).2).trans
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hd))
  · rename_i hu
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (lt_of_not_ge hu).le)
      (sq_nonneg _)

theorem cost_controls (hd : 0 < δ)
    (hc : mean x (cost S j q h) ≤ η * min 1 δ) :
    Concentrated S j q δ η h x := by
  intro E hE
  apply le_of_mul_le_mul_right _ (lt_min zero_lt_one hd)
  rw [Finset.sum_mul]
  have ht := mean_hasSum x (cost_in S j q h)
  refine le_trans ?_ ((ht.summable.sum_le_tsum E (fun μ _ =>
    mul_nonneg (sq_nonneg _) (cost_in S j q h μ).1)).trans (ht.tsum_eq.trans_le hc))
  exact Finset.sum_le_sum fun μ hm =>
    mul_le_mul_of_nonneg_left (min_le_min le_rfl (hE μ hm)) (sq_nonneg _)

#print axioms cost_small
#print axioms cost_controls

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
