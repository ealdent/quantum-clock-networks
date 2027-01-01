import TorusChargeCostRigidity

/-! # Quantitative rigidity without a hard cap -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


theorem tail_abs {w : AllMode → ℝ} (hw : ∀ a, |w a| ≤ freq a) (x : Sample)
    (h : 0 < x.2.1) : |tail w x| ≤ energy x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hn : 0 ≤ intensity x a := mul_nonneg h.le (Nat.cast_nonneg _)
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (hw a) hn

theorem stress4_energy (a b : Option I) (x : Sample) (h : 0 < x.2.1) :
    |stress4 x a b| ≤ energy x :=
  tail_abs (w:=fun i => block (vectorAt i) a b)
    (fun i => (block_le _ _ _).trans_eq (size_component i)) x h

theorem target_le (α : Labels) (a b : Option I) : |block (-flow α) a b| ≤ size (flow α) :=
  (block_le _ _ _).trans_eq (size_neg _)

theorem energy_floor (hp : Localized α ψ) (ha : HasFirst α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in escaping ψ, size (flow α) - ε < energy x := by
  filter_upwards [(proj_limit hp ha).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hε)),(law_limit ψ).eventually (positive ψ)] with x hx hh
  have hn : 0 ≤ tail (tilt (direction (flow α))) x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg hh.le (Nat.cast_nonneg _))
      (tilt_nonneg (direction_le _) _))
  rw [gap_eq] at hn
  change proj _ _ < _ at hx
  linarith

theorem excess4 (hp : Localized α ψ) (ha : HasFirst α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in escaping ψ, ∀ a b : Option I,
      |stress4 x a b - block (-flow α) a b| ≤ 2 * (energy x - size (flow α)) + ε := by
  have he : 0 < ε/3 := by positivity
  have hf : ∀ᶠ x in escaping ψ, ∀ j, |flux x j - (-flow α) j| < ε / 3 :=
    eventually_all.mpr fun j => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (flux_limit hp ha j) _ he
  filter_upwards [excess hp ha hε,energy_floor hp ha he,hf] with x hs hx hf' a b
  have ht (i : I) :
      |flux x i - (-flow α) i| ≤ 2 * (energy x - size (flow α)) + ε := by
    linarith only [hf' i,hx]
  cases a <;> cases b
  · rw [stress4_time,block_time,light,size_neg]
    apply abs_le.mpr
    constructor <;> linarith
  · rename_i j
    simp only [stress4,block_time,light]
    exact ht j
  · rename_i i
    simp only [stress4,block_time',light]
    exact ht i
  · rename_i i j
    have he' : block (-flow α) (some i) (some j) = tensor (flow α) i j := by
      simp [block,light,tensor,size_neg]
    rw [he']
    exact hs i j

theorem excess_total (hp : Localized α ψ) (ha : HasFirst α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in escaping ψ, ∀ a b : Option I,
      |stress4 x a b - block (-flow α) a b| ≤ 2 * (budget freq x.2 - minimum α) + ε := by
  have hs : HasSum (fun i => ‖α i‖^2 * freq i) (first α) := (show Summable _ from ha).hasSum
  have ht := retained_limit hp hs
  filter_upwards [excess4 hp ha (half_pos hε),
    ht.eventually (lt_mem_nhds (sub_lt_self _ (show 0 < ε/4 by positivity)))] with x hx hl a b
  change first α - ε/4 < slice (Active.modes x.1) freq x.2 at hl
  specialize hx a b
  rw [energy,tail_eq] at hx
  unfold minimum
  linarith only [hl,hx]

#print axioms energy_floor
#print axioms excess4
#print axioms excess_total

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
