import TorusChargeCostRepair

/-! # Balanced centers under both endpoint budgets -/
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


theorem finite_sum {R : Finset AllMode} (hs : ∀ i, i ∉ R → β i = 0) (w : AllMode → ℝ) :
    HasSum (fun i => ‖β i‖^2 * w i) (∑ i ∈ R, ‖β i‖^2 * w i) :=
  hasSum_sum_of_ne_finset_zero (fun i hi => by simp [hs i hi])

theorem tilt_identity {R : Finset AllMode} (hs : ∀ i, i ∉ R → β i = 0) (hb : Balanced β)
    (d : I → ℝ) : first β = ∑ i ∈ R, ‖β i‖^2 * tilt d i := by
  have ha : HasFirst β := (finite_sum hs freq).summable
  simpa [ha.balanced_iff.mp hb,proj] using (ha.tilt_sum d).unique (finite_sum hs (tilt d))

theorem rounded_le (R : Finset AllMode) {q : ℕ} (hq : 0 < q) (r : ℝ)
    {w : AllMode → ℝ} {W : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hs : HasSum (fun i => ‖α i‖^2 * w i) W) :
    ∑ i ∈ R, mass (r • α) R q i * w i ≤ r^2 * W := by
  have hb := (hs.summable.sum_le_tsum R
    (fun i _ => mul_nonneg (sq_nonneg _) (hw i))).trans_eq hs.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg r))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  simpa [norm_smul,Real.norm_eq_abs,mul_pow,mul_assoc] using
    mul_le_mul_of_nonneg_right (mass_bounds (r • α) R hq hi).2 (hw i)

/-- For a zero target energy there is no strict lower choice. In that case
the finite center has only homogeneous modes. -/
structure Center (α β : Labels) : Prop where
  balanced : Balanced β
  finite : (Function.support β).Finite
  nonzero : β ≠ 0
  power_lt : power β < power α
  below : first β < minimum α ∨ (first β = 0 ∧ minimum α = 0)

theorem repair_center (ha : HasFirst α) (hn : α ≠ 0) (R : Finset AllMode)
    {r δ : ℝ} (hr : 0 < r) (hr1 : r < 1) (hd : 0 < δ) :
    ∃ β, Center α β ∧ ∀ i ∈ R, ‖β i - r • α i‖ < δ := by
  have hr2 : r^2 < 1 := pow_lt_one₀ hr.le hr1 (by decide)
  have hp := Capped.power_pos ha.square hn
  have hgap : 0 < power α - r^2 * power α := sub_pos.mpr (mul_lt_of_lt_one_left hp hr2)
  obtain ⟨q,hq,hqd,hqp⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds (pow_pos hd 2))).and
      (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hgap)))).exists
  let x : Labels := r • α
  obtain ⟨m,hm⟩ := cancel x R q
  let β := repaired x R q m
  have hs : ∀ i, i ∉ insert m R → β i = 0 := repaired_support x R q m
  have hb : Balanced β := Escape.balanced_of_sum hs (fun j =>
    (repaired_sum x R q m (component j)).trans (hm j))
  refine ⟨β,⟨hb,?_,repaired_ne _ _ hq _,?_,?_⟩,
    fun _ hi => repaired_close x R hq hd hqd m hi⟩
  · exact (insert m R).finite_toSet.subset (fun i hi => Classical.byContradiction fun hn' => hi (hs i hn'))

  · have hu : HasSum (fun i => ‖α i‖^2 * (1:ℝ)) (power α) := by
      simpa only [mul_one] using (show Summable (fun i => ‖α i‖^2) from ha.square).hasSum
    have he := repaired_sum x R q m (fun _ => 1)
    simp only [mul_one] at he
    rw [Capped.power_eq_sum hs, show β = repaired x R q m from rfl,he]
    have hle := rounded_le R hq r (fun _ => zero_le_one) hu
    simp only [mul_one] at hle
    exact (add_le_add_right hle _).trans_lt ((lt_sub_iff_add_lt'.mp hqp))
  obtain ⟨d,hd',hz⟩ := tilt_zero m
  have hle : first β ≤ r^2 * minimum α := by
    rw [tilt_identity hs hb d,show β = repaired x R q m from rfl,repaired_sum,hz,mul_zero,add_zero]
    exact (rounded_le R hq r (tilt_nonneg hd') (ha.tilt_sum d)).trans
      (mul_le_mul_of_nonneg_left (tilt_max hd' _) (sq_nonneg r))
  rcases (minimum_nonneg α).eq_or_lt with h|h
  · right
    exact ⟨le_antisymm (by simpa [← h] using hle) (first_nonneg _),h.symm⟩
  exact Or.inl (hle.trans_lt (mul_lt_of_lt_one_left h hr2))

/-- No lattice approximation is needed for the defect after rounding the
intensities. One compensating slot may even coincide with a retained slot. -/
theorem centers (ha : HasFirst α) (hn : α ≠ 0) :
    ∃ β : ℕ → Labels, Tendsto β atTop (𝓝 α) ∧ ∀ n, Center α (β n) := by
  obtain ⟨R,hR⟩ := exists_seq_tendsto (atTop : Filter (Finset AllMode))
  choose β hb he using fun n => repair_center ha hn (R n)
    (Escape.inward_bounds n).1 (Escape.inward_bounds n).2 (tolerance_pos n)
  refine ⟨β,tendsto_pi_nhds.mpr ?_,hb⟩
  intro j
  have ht : Tendsto (fun n => Escape.inward n • α j) atTop (𝓝 (α j)) := by
    simpa using Escape.inward_limit.smul (tendsto_const_nhds (x := α j))
  have hz : Tendsto (fun n => β n j - Escape.inward n • α j) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ tolerance_zero
    filter_upwards [hR.eventually (eventually_ge_atTop ({j} : Finset AllMode))] with n hj
    exact (he n j (hj (Finset.mem_singleton_self _))).le
  simpa using hz.add ht

#print axioms repair_center
#print axioms centers

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
