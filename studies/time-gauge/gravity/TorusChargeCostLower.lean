import TorusChargeCostTilt

/-! # Localization forces the surcharge in probability and expectation -/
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


variable {B : ℝ}

theorem budget_tilt (d : I → ℝ) (p : ℝ × AllOcc) (h : momentum p.2 = 0) :
    budget (tilt d) p = budget freq p := by
  have hs (μ : AllOcc) :
      (μ.map (tilt d)).sum = (μ.map freq).sum + proj d (momentum μ) := by
    induction μ using Multiset.induction_on with
    | empty => simp [proj,momentum]
    | cons i μ ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons]
      simp only [tilt,proj,momentum,Multiset.map_cons,Multiset.sum_cons,mul_add,
        Finset.sum_add_distrib]
      ring
  simp [budget,hs,h,proj]

def slice (F : Finset AllMode) (w : AllMode → ℝ) (p : ℝ × AllOcc) :=
  ∑ i ∈ F, p.1 * (p.2.count i : ℝ) * w i

theorem slice_limit (hp : Localized α ψ) (F : Finset AllMode) (w : AllMode → ℝ) :
    Tendsto (slice F w) (occupationLaw ψ) (𝓝 (∑ i ∈ F, ‖α i‖^2 * w i)) :=
  tendsto_finset_sum F fun i _ => (hp.occupation_limit i).mul_const (w i)

theorem slice_le (F : Finset AllMode) {w : AllMode → ℝ} (hw : ∀ i, 0 ≤ w i)
    (p : ℝ × AllOcc) (hh : 0 ≤ p.1) : slice F w p ≤ budget w p := by
  rw [budget_eq,slice]
  have he : ∑ i ∈ F, p.1 * (p.2.count i : ℝ) * w i =
      ∑ i ∈ F ∩ p.2.toFinset, p.1 * (p.2.count i : ℝ) * w i := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun i hi hn => ?_
    have hz : i ∉ p.2 := fun h => hn (Finset.mem_inter.mpr ⟨hi,Multiset.mem_toFinset.mpr h⟩)
    simp [Multiset.count_eq_zero_of_notMem hz]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ =>
    mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) (hw i)

/-- Any subsequence with nonvanishing probability under a fixed cap must pay
for both the observed modes and an opposite translation charge in the tail. -/
theorem necessary (hp : Localized α ψ)
    (h : ∃ᶠ p in occupationLaw ψ, budget freq p ≤ B) : HasFirst α ∧ minimum α ≤ B := by
  have hf (F : Finset AllMode) : ∑ i ∈ F, ‖α i‖^2 * freq i ≤ B :=
    le_of_tendsto_of_frequently (slice_limit hp F freq)
      ((h.and_eventually (positive ψ)).mono fun p h' =>
        (slice_le F freq_nonneg p h'.2.le).trans h'.1)
  have ha : HasFirst α := summable_of_sum_le
    (fun i => mul_nonneg (sq_nonneg _) (freq_nonneg i)) hf
  refine ⟨ha, ?_⟩
  let d := direction (flow α)
  have hs := ha.tilt_sum d
  rw [show proj d (flow α) = size (flow α) from direction_eq _] at hs
  change Tendsto (fun F => ∑ i ∈ F, ‖α i‖^2 * tilt d i) atTop (𝓝 (minimum α)) at hs
  apply le_of_tendsto' hs
  intro F
  apply le_of_tendsto_of_frequently (slice_limit hp F (tilt d))
  refine (h.and_eventually ((positive ψ).and (neutral_ae ψ))).mono ?_
  intro p h'
  exact (slice_le F (tilt_nonneg (direction_le _)) p h'.2.1.le).trans
    ((budget_tilt d p h'.2.2).trans_le h'.1)

theorem lower (hp : Localized α ψ) (h : B < minimum α) :
    ∀ᶠ p in occupationLaw ψ, B < budget freq p := by
  have hn : ¬∃ᶠ p in occupationLaw ψ, budget freq p ≤ B :=
    fun h' => (necessary hp h').2.not_gt h
  simpa [not_frequently] using hn

theorem unbounded (hp : Localized α ψ) (ha : ¬HasFirst α) :
    Tendsto (budget freq) (occupationLaw ψ) atTop := by
  apply tendsto_atTop.2
  intro b
  have hn : ¬∃ᶠ p in occupationLaw ψ, budget freq p < b :=
    fun h' => ha (necessary hp (h'.mono fun _ h => h.le)).1
  simpa [not_frequently] using hn

theorem necessary_mean (hp : Localized α ψ)
    (h : ∃ᶠ t in 𝓝[>] (0:ℝ), MeanBound freq (ψ t).val t B) :
    HasFirst α ∧ minimum α ≤ B := by
  refine ⟨(necessary hp (frequent_budget hp.unit h (lt_add_one B))).1, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  exact (necessary hp (frequent_budget hp.unit h (lt_add_of_pos_right B hε))).2

#print axioms lower
#print axioms unbounded
#print axioms necessary_mean

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
