import TorusShellQuiet

/-! # Rational neutral centers at site-dependent precision -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open Packet (HasAxes Balanced ax Admissible)

private theorem uncorrected (hs : HasAxes S) (y : Mode S → ℂ) (q : ℕ) (i : Mode S)
    (hi : ¬ ∃ j d, i = ax hs j d) :
    (Packet.corrected hs y q).count i = Packet.rounded y q i := by
  rw [Packet.corrected,Multiset.count_add,Packet.count_raw,Packet.repair,Packet.count_additive]
  rw [Finset.sum_eq_zero,add_zero]
  intro j _
  rw [Multiset.count_nsmul,Multiset.count_singleton]
  split
  · rename_i he
    exact (hi ⟨j,_,he⟩).elim
  simp

/-- Only the three coordinate axes pay for the charge correction. Every other mode
can be approximated to its own prescribed precision, however small. -/
theorem weighted_grid {α : Packet.Labels} (ha : Balanced α) {δ : AllMode → ℝ}
    (hd : ∀ j, 0 < δ j) :
    ∀ᶠ S : Finset Site in atTop, ∃ z : Mode S → ℂ, Packet.Admissible z ∧
      ∀ i, ‖z i - α (embed S i)‖ < δ (embed S i) := by
  have hc : ∀ᶠ S : Finset Site in atTop, ∀ (j : I) (d : Bool),
      Packet.cost α S < δ (.inr (Packet.axis j,d)) ^ 2 :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      ha.cost_zero.eventually (gt_mem_nhds (pow_pos (hd _) 2))
  filter_upwards [Packet.eventually_axes,hc] with S hs he
  let y := α ∘ embed S
  have hu : ∀ᶠ q : ℕ in atTop, ∀ (j : I) (d : Bool),
      Packet.fee y q < δ (.inr (Packet.axis j,d)) ^ 2 :=
    eventually_all.mpr fun j => eventually_all.mpr fun d =>
      (Packet.fee_limit α S).eventually (gt_mem_nhds (he j d))
  have hl : ∀ᶠ q : ℕ in atTop, ∀ i : Mode S, 1 / (q:ℝ) < δ (embed S i) ^ 2 :=
    eventually_all.mpr fun i =>
      tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (pow_pos (hd _) 2))
  obtain ⟨q,hq,hlo,hhi⟩ := ((eventually_gt_atTop (0:ℕ)).and (hl.and hu)).exists
  let μ := Packet.corrected hs y q
  let r : Mode S → ℝ := fun i => (μ.count i : ℝ)/q
  have hr (i : Mode S) : 0 ≤ r i := by unfold r; positivity
  refine ⟨fun i => Real.sqrt (r i) • Packet.phase (y i),
    ⟨q,hq,μ,Packet.corrected_neutral hs y q,?_⟩,?_⟩
  · intro i
    rw [norm_smul,Packet.phase_unit,mul_one,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hr i)]
  intro i
  obtain ⟨hleft,hright⟩ := Packet.correction_bounds hs y hq i
  refine Packet.phase_close (hd _) (hr i) ((sub_lt_sub_left (hlo i) _).trans_le hleft) ?_
  by_cases he' : ∃ j d, i = ax hs j d
  · obtain ⟨j,d,rfl⟩ := he'
    exact hright.trans_lt (add_lt_add_left (hhi j d) _)
  unfold r μ
  rw [uncorrected hs y q i he']
  exact (Packet.rounded_bounds y hq i).2.trans_lt (lt_add_of_pos_right _ (pow_pos (hd _) 2))

#print axioms weighted_grid

end ADM.Quantum.AntiWick.Infinite.Shell
