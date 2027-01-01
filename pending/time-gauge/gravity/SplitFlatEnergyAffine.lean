import SplitFlatEnergyTail
import SplitFlatDegree

/-! # Displaced averages with cancellation across sites -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

variable {K : ℕ} {b d : ℝ}

/-- Only the value and first variation of the total classical symbol need vanish. -/
theorem sum_displaced_tail (P : Cell n → Chart n Slot) (z : Raw n) (d : ℝ)
    (hl : ∀ x, (P x).On (fun l => l.length ≤ K))
    (h₀ : ∑ x, (P x).eval z = 0)
    (h₁ : ∀ v : Raw n, ∑ x, (traced v (P x)).eval z = 0) :
    ∑ x, (P x).wick (Semi.displaced (Fock n) z d) =
      ∑ k ∈ Ico 2 (K+1), (d : ℂ)^k • ∑ x, (degree z k (P x)).wick (Fock n) := by
  have hw (x : Cell n) := degree_wick (hl x) (Fock n) z d
  simp only [hw]
  rw [sum_comm]
  simp only [← Finset.smul_sum]
  symm
  apply sum_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
  intro i hi hni
  have he : i < 2 := lt_of_not_ge fun h₂ => hni (mem_Ico.mpr ⟨h₂,mem_range.mp hi⟩)
  rw [← Block.wick_collect]
  suffices (Block.collect univ fun x => degree z i (P x)).wick (Fock n) = 0 by
    rw [this, smul_zero]
  apply Repeat.wick_zero
  intro v
  interval_cases i
  · simpa only [Block.eval_collect, degree_zero_eval] using h₀
  simpa only [Block.eval_collect, degree_one_eval] using h₁ v

/-- Local degree and mass bounds control the whole average once both
the scalar term and the first variation vanish after summing over sites. -/
theorem average_displaced_bound (P : Cell n → Chart n Slot) (z : Raw n)
    (hz : ∀ a, |z a| ≤ 1) (hd : d^2 * count n ≤ 1) (hb : 0 ≤ b)
    (hm : ∀ x, Cost.mass (P x) ≤ b)
    (hl : ∀ x, (P x).On (fun l => l.length ≤ K))
    (hs : ∀ x, (P x).On (Cost.localWords x))
    (h₀ : ∑ x, (P x).eval z = 0)
    (h₁ : ∀ v : Raw n, ∑ x, (traced v (P x)).eval z = 0) :
    ‖Finite.embed ((count n : ℂ)⁻¹ •
      ∑ x, (P x).wick (Semi.displaced (Fock n) z d) 1)‖ ≤
      tailConst 2 (Ico 2 (K+1)) * Real.sqrt (count n) * d^2 * (2^K * b) := by
  rw [← LinearMap.sum_apply, sum_displaced_tail P z d hl h₀ h₁]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  exact block_average_tail (r := 2) (Ico 2 (K+1)) (fun k x => degree z k (P x))
    (fun _ h => (mem_Ico.mp h).1) hd (by positivity)
    (fun k _ x => (degree_mass (hl x) z hz k).trans
      (mul_le_mul_of_nonneg_left (hm x) (by positivity)))
    (fun k _ x => degree_length z k (P x))
    (fun k _ x => degree_local (hs x) z k)

#print axioms sum_displaced_tail
#print axioms average_displaced_bound

end ADM.Split.FlatPair
