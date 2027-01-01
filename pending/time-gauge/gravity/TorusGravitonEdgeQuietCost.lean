import TorusGravitonEdgeQuietEnergy
import TorusGravitonEdgeObserve
import TorusChargeCostBase

/-! # Hard preparation budgets for the actual 24-site experiment

The particle and linear-frequency costs below are at launch. The bound
on the separate clipped energy meter holds throughout the evolution.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Edge

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite
open AntiWick.Infinite.Packet (Labels)
open AntiWick.Infinite.Occupation (ModeBound)
open Sample (Hilbert)

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h C M ε η δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N : ℕ}
  {y : Hilbert} {f : Labels → ℝ} {U : Set Labels}

open LatticeCharge (Site)

theorem PairBox.card {S : Finset Site} {μ : AllOcc} (hb : PairBox S N μ) :
    μ.card ≤ 2 * S.card * N := by
  have hs : μ.toFinset ⊆ S.image left ∪ S.image right := by
    intro j hj
    obtain ⟨i,hi,hj⟩ := hb.only j (Multiset.mem_toFinset.mp hj)
    rcases hj with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have hc : μ.toFinset.card ≤ 2 * S.card := by
    rw [two_mul]
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
  calc
    _ = ∑ j ∈ μ.toFinset, μ.count j := (Multiset.toFinset_sum_count_eq _).symm
    _ ≤ ∑ _j ∈ μ.toFinset, N := Finset.sum_le_sum (fun j _ => hb.cap j)
    _ = μ.toFinset.card * N := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem Affordable.action (hb : Affordable h N) (hh : 0 < h) :
    h * N ≤ h ^ ((127:ℝ)/128) := by
  have he : h ^ ((1:ℝ)/128) * h ^ ((127:ℝ)/128) = h := by
    rw [← Real.rpow_add hh]
    norm_num
  calc
    _ ≤ h * ((N:ℝ)+1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh.le
    _ = (((N:ℝ)+1) * h ^ ((1:ℝ)/128)) * h ^ ((127:ℝ)/128) := by
      rw [mul_assoc,he,mul_comm]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (hb.power hh)

/-- Every supported occupation pays at most these two costs. -/
theorem input_caps (hh : 0 < h) (hb : Affordable h N) (μ : AllOcc)
    (hμ : (input N).val μ ≠ 0) :
    h * μ.card ≤ 48 * h ^ ((127:ℝ)/128) ∧
      Packet.Charge.budget Packet.Cost.freq (h,μ) ≤ 192 * h ^ ((127:ℝ)/128) := by
  have hm := (prepared N).support μ hμ
  have hc : μ.card ≤ 48 * N := by
    simpa only [sites_card,show (2:ℕ)*24 = 48 from rfl] using hm.card
  have hq : h * μ.card ≤ 48 * h ^ ((127:ℝ)/128) := by
    calc
      _ ≤ h * (48 * (N:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hh.le
      _ = 48 * (h * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb.action hh) (by norm_num)
  refine ⟨hq,?_⟩
  have hf (j : AllMode) (hj : j ∈ μ.toFinset) : Packet.Cost.freq j ≤ 4 := by
    obtain ⟨i,hi,he⟩ := hm.only j (Multiset.mem_toFinset.mp hj)
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hi
    have hl : siteFreq (sensor l) ≤ 4 := by rw [sensor_freq]; exact tone_le _
    rcases he with rfl|rfl
    · rw [left,Packet.Cost.freq_wave]; exact hl
    · rw [right,Packet.Cost.freq_wave]; exact hl
  rw [Packet.Charge.budget_eq]
  calc
    _ ≤ ∑ j ∈ μ.toFinset, h * (μ.count j:ℝ) * 4 := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hf i hi) (by positivity)
    _ = h * μ.card * 4 := by
      rw [← Finset.sum_mul,← Finset.mul_sum,← Nat.cast_sum,Multiset.toFinset_sum_count_eq]
    _ ≤ _ := by linarith only [hq]

theorem input_mean_cost (hh : 0 < h) (hb : Affordable h N) :
    Packet.Charge.MeanBound Packet.Cost.freq (input N).val h (192 * h ^ ((127:ℝ)/128)) :=
  Packet.Charge.MeanBound.of_cap (prepared N).unit (by positivity)
    (fun μ hμ => (input_caps hh hb μ hμ).2)

/-- No high-frequency occupation budget can hide in an exceptional
component of the input. -/
theorem input_cost_vanishes (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ μ : AllOcc, (input (cap h)).val μ ≠ 0 →
      h * μ.card < ε ∧ Packet.Charge.budget Packet.Cost.freq (h,μ) < ε := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun h : ℝ => 192 * h ^ ((127:ℝ)/128)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (127:ℝ)/128 ≠ 0),mul_zero] using
      (hh.rpow_const (Or.inr (by norm_num : 0 ≤ (127:ℝ)/128))).const_mul 192
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),ht.eventually (gt_mem_nhds hε)]
    with h ha he μ hμ
  obtain ⟨hc,hf⟩ := input_caps ha.1 (cap_budget ha.1 ha.2) μ hμ
  exact ⟨hc.trans_lt ((mul_le_mul_of_nonneg_right (by norm_num : (48:ℝ) ≤ 192)
    (Real.rpow_nonneg ha.1.le _)).trans_lt he),hf.trans_lt he⟩

#print axioms PairBox.card
#print axioms input_caps
#print axioms input_mean_cost
#print axioms input_cost_vanishes

end ADM.Quantum.Osgood.Pair.Edge
