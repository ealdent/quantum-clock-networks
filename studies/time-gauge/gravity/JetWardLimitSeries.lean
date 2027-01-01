import JetWardLimitTopology
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Smooth subseries of rapidly decaying tests parametrized by the Cantor cube -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set
open scoped ContDiff Topology
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1400000

def Rapid (g : ℕ → R) : Prop := ∀ n, Jets n ((1/2:ℝ)^n) (g n)

namespace Rapid
variable {g : ℕ → R} (hg : Rapid g)

abbrev Cube := ℕ → Bool

def chooseTest (g : ℕ → R) (z : Cube) (n : ℕ) : R := if z n then g n else 0

include hg

theorem selected (z : Cube) : Rapid (chooseTest g z) := by
  intro n k hk x
  unfold chooseTest
  split
  · exact hg n k hk x
  · rw [jet_zero,norm_zero]; positivity

private theorem majorant :
    ∃ b : ℕ → ℕ → ℝ, (∀ k, Summable (b k)) ∧
      ∀ k n x, ‖jet k (g n) x‖ ≤ b k n := by
  choose C _ hC using fun k n => jet_bound k (g n)
  refine ⟨fun k n => if k ≤ n then (1/2:ℝ)^n else C k n,fun k => ?_,fun k n x => ?_⟩
  · apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).congr_atTop
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [if_pos hn]
  · dsimp only
    split
    · exact hg n k ‹_› x
    · exact hC k n x

theorem smooth_sum : ContDiff ℝ ∞ (fun x => ∑' n, (g n).val x) := by
  obtain ⟨b,hb,hB⟩ := hg.majorant
  exact contDiff_tsum (f := fun n => (g n).val) (v := b) (N := ⊤)
    (fun n => smooth (g n)) (fun k _ => hb k) (fun k n x _ => hB k n x)

def series : R := ⟨fun x => ∑' n, (g n).val x, hg.smooth_sum,
  fun i x => tsum_congr (fun n => periodic (g n) i x)⟩

theorem series_jet (k : ℕ) (x : Point) :
    jet k hg.series x = ∑' n, jet k (g n) x := by
  obtain ⟨b,hb,hB⟩ := hg.majorant
  exact iteratedFDeriv_tsum_apply (f := fun n => (g n).val) (v := b) (N := ⊤)
    (fun n => smooth (g n)) (fun j _ => hb j) (fun j n y _ => hB j n y)
    (k:=k) le_top x

theorem summable_jet (k : ℕ) (x : Point) : Summable (fun n => jet k (g n) x) := by
  obtain ⟨_,hb,hB⟩ := hg.majorant
  exact .of_norm_bounded (hb k) (fun n => hB k n x)

theorem summable_eval (x : Point) : Summable (fun n => (g n).val x) := by
  obtain ⟨_,hb,hB⟩ := hg.majorant
  exact .of_norm_bounded (hb 0) fun n => by simpa only [jet,norm_iteratedFDeriv_zero] using hB 0 n x

def sample (z : Cube) : R := (hg.selected z).series

theorem toggle (z : Cube) (j : ℕ) :
    hg.sample (Function.update z j true) - hg.sample (Function.update z j false) = g j := by
  apply eval_ext
  intro x
  rw [map_sub]
  let a := Function.update z j true
  let b := Function.update z j false
  change (∑' n, (chooseTest g a n).val x) - (∑' n, (chooseTest g b n).val x) = _
  rw [← ((hg.selected a).summable_eval x).tsum_sub ((hg.selected b).summable_eval x),
    tsum_eq_single j]
  · simp only [a,b,chooseTest,Function.update_self,if_true,Bool.false_eq_true,if_false]
    change (g j).val x - 0 = (g j).val x
    simp
  · intro n hn
    simp only [a,b,chooseTest,Function.update_of_ne hn,sub_self]

theorem jet_tail (k N : ℕ) (hk : k ≤ N) (x : Point) :
    ‖∑' n, jet k (g (n+N)) x‖ ≤ ∑' n, (1/2:ℝ)^(n+N) := by
  have hs : Summable fun n : ℕ => (1/2:ℝ)^(n+N) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).comp_injective (fun _ _ h => Nat.add_right_cancel h)
  have hb (n : ℕ) : ‖jet k (g (n+N)) x‖ ≤ (1/2:ℝ)^(n+N) := hg _ k (by omega) x
  have hu : Summable (fun n => ‖jet k (g (n+N)) x‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hb hs
  exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum hb hs)

theorem near (z : Cube) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y in 𝓝 z, Jets m δ (hg.sample y - hg.sample z) := by
  have ht := tendsto_sum_nat_add (fun k => (1/2:ℝ)^k)
  obtain ⟨N,hm,hN⟩ := ((eventually_ge_atTop m).and
    (ht.eventually (gt_mem_nhds (half_pos hδ)))).exists
  have hs : ∀ᶠ y in 𝓝 z, ∀ i ∈ Finset.range N, y i = z i := by
    rw [eventually_all_finset]
    intro i _
    exact (continuous_apply i).continuousAt (x := z) |>.eventually
      ((isOpen_discrete {z i}).mem_nhds (Set.mem_singleton _))
  filter_upwards [hs] with y hy
  intro k hk x
  have eq : ∑ i ∈ Finset.range N, jet k (chooseTest g y i) x =
      ∑ i ∈ Finset.range N, jet k (chooseTest g z i) x :=
    Finset.sum_congr rfl fun i hi => by simp only [chooseTest,hy i hi]
  rw [jet_sub,sample,sample,series_jet,series_jet,
    ← ((hg.selected y).summable_jet k x).sum_add_tsum_nat_add N,
    ← ((hg.selected z).summable_jet k x).sum_add_tsum_nat_add N,eq,
    add_sub_add_left_eq_sub]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((hg.selected y).jet_tail k N (hk.trans hm) x)
    ((hg.selected z).jet_tail k N (hk.trans hm) x)).trans
  change (∑' n, (1/2:ℝ)^(n+N)) < δ/2 at hN
  linarith

#print axioms near
#print axioms toggle
end Rapid
end ADM.Quantum.JetWard.Regulated
