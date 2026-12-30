import TorusPacketLift

/-! # Rational, exactly neutral intensities dominated by a prescribed profile -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


namespace Active

abbrev Index := Finset Site × ℕ

/-- Take large sections and then a sufficiently fine grid for each section. -/
def refineGrid : Filter Index := atTop.curry atTop

theorem in_sections {P : Finset Site → Prop} (h : ∀ᶠ S in atTop, P S) :
    ∀ᶠ n in refineGrid, P n.1 :=
  eventually_curry_iff.mpr (h.mono fun _ hx => Eventually.of_forall fun _ => hx)

theorem refine_limit {f : Index → ℝ} {u : Finset Site → ℝ} {a : ℝ}
    (h : ∀ S, Tendsto (fun q : ℕ => f (S,q)) atTop (𝓝 (u S)))
    (hu : Tendsto u atTop (𝓝 a)) : Tendsto f refineGrid (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Metric.tendsto_nhds.mp hu _ (half_pos he)] with S hs
  filter_upwards [Metric.tendsto_nhds.mp (h S) _ (half_pos he)] with q hq
  exact (dist_triangle _ (u S) _).trans_lt ((add_lt_add hq hs).trans_le (by linarith))

def reduced (α : Labels) (b : ℝ) (q : ℕ) (i : AllMode) : ℚ :=
  (⌊(q:ℝ) * (b * ‖α i‖^2)⌋₊ : ℚ) / q

variable {α : Labels} {b : ℝ}

theorem reduced_zero {i : AllMode} (hi : α i = 0) (b : ℝ) (q : ℕ) :
    reduced α b q i = 0 := by simp [reduced,hi]

theorem reduced_limit (α : Labels) (hb : 0 < b) (i : AllMode) :
    Tendsto (fun q : ℕ => (reduced α b q i : ℝ)) atTop (𝓝 (b * ‖α i‖^2)) := by
  have hl := (tendsto_const_nhds (x:=b * ‖α i‖^2)).sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  simp only [reduced,Rat.cast_div,Rat.cast_natCast]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hp : 0 < (q:ℝ) := by positivity
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp,mul_comm (b * _)]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [eventually_gt_atTop 0] with q hq
    have hp : 0 < (q:ℝ) := by positivity
    rw [div_le_iff₀ hp,mul_comm (b * _)]
    exact Nat.floor_le (by positivity)

theorem reduced_bounds (α : Labels) (hb : 0 < b) (hle : b < 1) (i : AllMode) (q : ℕ) :
    0 ≤ (reduced α b q i : ℝ) ∧ (reduced α b q i : ℝ) ≤ ‖α i‖^2 := by
  simp only [reduced,Rat.cast_div,Rat.cast_natCast]
  refine ⟨by positivity,?_⟩
  by_cases hq : q = 0
  · subst q
    simp
  have hp : 0 < (q:ℝ) := by positivity
  apply le_trans _ (mul_le_of_le_one_left (sq_nonneg _) hle.le)
  rw [div_le_iff₀ hp,mul_comm (b * _)]
  exact Nat.floor_le (by positivity)

def imbalance (α : Labels) (b : ℝ) (n : Index) : Vector :=
  ∑ i ∈ modes n.1, reduced α b n.2 i • weight i

theorem imbalance_mem (α : Labels) (b : ℝ) (n : Index) :
    imbalance α b n ∈ LinearMap.range (row α) := by
  refine ⟨∑ i ∈ modes n.1, Finsupp.single i (reduced α b n.2 i),?_⟩
  simp only [row,map_sum,Finsupp.linearCombination_single,imbalance]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : α i = 0
  · rw [reduced_zero hi,zero_smul,zero_smul]
  · simp only [col,if_neg hi]

theorem imbalance_limit (ha : Balanced α) (hb : 0 < b) (j : I) :
    Tendsto (fun n => (imbalance α b n j : ℝ)) refineGrid (𝓝 0) := by
  refine refine_limit (u:=fun S => b * drift α S j) ?_ ?_
  · intro S
    simp only [imbalance,modes,Finset.sum_map,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Rat.cast_sum,Rat.cast_mul,weight_cast,component_embed,drift,Finset.mul_sum]
    refine tendsto_finset_sum _ fun i _ => ?_
    rw [← mul_assoc]
    exact (reduced_limit α hb (embed S i)).mul_const _
  · simpa only [mul_zero] using (ha.drift_zero j).const_mul b

def Lift.subgrid (L : Lift α) (b : ℝ) (n : Index) (i : AllMode) : ℚ :=
  reduced α b n.2 i - L.change (imbalance α b n) i

theorem Lift.subgrid_limit (L : Lift α) (ha : Balanced α) (hb : 0 < b) (i : AllMode) :
    Tendsto (fun n => (L.subgrid b n i : ℝ)) refineGrid (𝓝 (b * ‖α i‖^2)) := by
  have ht : Tendsto (fun n : Index => (reduced α b n.2 i : ℝ)) refineGrid
      (𝓝 (b * ‖α i‖^2)) := refine_limit (u:=fun _ => b * ‖α i‖^2)
        (fun _ => reduced_limit α hb i) tendsto_const_nhds
  simpa only [subgrid,Rat.cast_sub,sub_zero] using ht.sub (L.limit i (imbalance_limit ha hb))

theorem Lift.subgrid_zero (L : Lift α) (b : ℝ) (n : Index) (hs : L.slots ⊆ modes n.1) :
    ∑ i ∈ modes n.1, L.subgrid b n i • weight i = 0 := by
  simp only [subgrid,sub_smul,Finset.sum_sub_distrib,L.undo (imbalance_mem α b n) hs]
  exact sub_self _

/-- Strict slack comes from the factor b on the fixed finite set of active
repair modes. All other coefficients remain unchanged after rounding down. -/
theorem Lift.subgrid_bounds (L : Lift α) (ha : Balanced α) (hb : 0 < b) (hle : b < 1) :
    ∀ᶠ n in refineGrid, ∀ i,
      0 ≤ (L.subgrid b n i : ℝ) ∧ (L.subgrid b n i : ℝ) ≤ ‖α i‖^2 := by
  have hx : ∀ᶠ n in refineGrid, ∀ i ∈ L.slots,
      0 ≤ (L.subgrid b n i : ℝ) ∧ (L.subgrid b n i : ℝ) ≤ ‖α i‖^2 := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    by_cases hi : α i = 0
    · exact Eventually.of_forall fun _ => by simp [subgrid,change,reduced_zero hi,hi]
    · have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)
      exact (L.subgrid_limit ha hb i).eventually (Icc_mem_nhds
        (mul_pos hb hp) (mul_lt_of_lt_one_left hp hle))
  filter_upwards [hx] with n hn
  intro i
  by_cases hi : i ∈ L.slots
  · exact hn i hi
  · rw [subgrid,L.off _ hi,sub_zero]
    exact reduced_bounds α hb hle i n.2

#print axioms imbalance_limit
#print axioms Lift.subgrid_bounds
#print axioms Lift.subgrid_zero

end Active

end ADM.Quantum.AntiWick.Infinite.Packet
