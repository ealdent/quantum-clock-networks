import TorusCappedPacket

/-! # Balancing any finite cylinder with arbitrarily little additional power -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Escape
open Filter TorusSpace
open scoped Topology
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

/-- A genuine forward lattice site of first polarization at height K + 1. -/
def high (K : ℕ) (j : I) : Site :=
  (⟨fun k => if k = j then (K : ℤ) + 1 else 0, by
    unfold TensorForm.Forward
    fin_cases j <;> simp⟩, 0)

/-- Use the sign opposite the defect in coordinate j. -/
def slot (d : I → ℝ) (K : ℕ) (j : I) : AllMode :=
  .inr (high K j, decide (d j < 0))

theorem slot_injective (d : I → ℝ) (K : ℕ) : Function.Injective (slot d K) := by
  intro j k h
  have he := congrArg (fun p : Site × Bool => p.1.1.val j) (Sum.inr.inj h)
  by_contra hn
  simp [high, hn] at he
  omega

theorem fresh (R : Finset AllMode) :
    ∀ᶠ K : ℕ in atTop, ∀ (j : I) (b : Bool), Sum.inr (high K j, b) ∉ R := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun b => ?_
  have hi : Function.Injective (fun K => Sum.inr (high K j, b) : ℕ → AllMode) := by
    intro k l h
    have he := congrArg (fun p : Site × Bool => p.1.1.val j) (Sum.inr.inj h)
    simpa [high] using he
  exact (hi.tendsto_cofinite.mono_left atTop_le_cofinite).eventually R.eventually_cofinite_notMem

def amp (d : I → ℝ) (K : ℕ) (j : I) : ℂ :=
  Real.sqrt (|d j| / ((K : ℝ) + 1))

theorem amp_sq (d : I → ℝ) (K : ℕ) (j : I) :
    ‖amp d K j‖ ^ 2 = |d j| / ((K : ℝ) + 1) := by
  rw [amp, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

theorem cancellation (d : I → ℝ) (K : ℕ) (j : I) :
    ∑ k : I, ‖amp d K k‖ ^ 2 * component j (slot d K k) = -d j := by
  rw [Finset.sum_eq_single j]
  · have hk : (K : ℝ) + 1 ≠ 0 := by positivity
    rw [amp_sq]
    by_cases hd : d j < 0
    · simp [slot, high, component, hd, abs_of_neg hd, div_mul_cancel₀ _ hk]
    · simp [slot, high, component, hd, abs_of_nonneg (le_of_not_gt hd)]
      rw [← neg_add_rev, mul_neg, div_mul_cancel₀ _ hk]
  · intro k _ hk
    simp [slot, high, component, Ne.symm hk]
  · simp

theorem cost_zero (d : I → ℝ) :
    Tendsto (fun K => ∑ j : I, ‖amp d K j‖ ^ 2) atTop (𝓝 0) := by
  simp only [amp_sq, ← Finset.sum_div]
  simpa [tolerance, mul_div_assoc] using tolerance_zero.const_mul (∑ j : I, |d j|)

/-- On finite support one can sum signed modes first, then pair the signs. -/
theorem balanced_of_sum {R : Finset AllMode} {β : Labels}
    (hs : ∀ i, i ∉ R → β i = 0)
    (hz : ∀ j : I, ∑ i ∈ R, ‖β i‖ ^ 2 * component j i = 0) :
    Balanced β := by
  intro j
  change Tendsto (fun S : Finset Site => ∑ i ∈ S, paired β j i) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Active.covers R] with S hS
  have he : ∑ i ∈ Active.modes S, ‖β i‖ ^ 2 * component j i = drift β S j := by
    simp [Active.modes, drift]
  rw [← drift_eq, ← he, ← hz j]
  exact Finset.sum_subset hS fun i _ hi => by simp [hs i hi]

def defect (R : Finset AllMode) (α : Labels) (j : I) : ℝ :=
  ∑ i ∈ R, ‖α i‖ ^ 2 * component j i

/-- At any fresh height, exactly one slot per coordinate suffices. The
power cost is the sum of the absolute defects divided by the height. -/
theorem repair (R : Finset AllMode) (α : Labels) (K : ℕ)
    (hf : ∀ (j : I) (b : Bool), Sum.inr (high K j, b) ∉ R) :
    ∃ β : Labels, Balanced β ∧ (∀ i ∈ R, β i = α i) ∧
      (∀ i, i ∉ R ∪ Finset.univ.image (slot (defect R α) K) → β i = 0) ∧
      power β = (∑ i ∈ R, ‖α i‖ ^ 2) + ∑ j : I, ‖amp (defect R α) K j‖ ^ 2 := by
  let d := defect R α
  let f := slot d K
  let T := Finset.univ.image f
  let β : Labels := fun i => if i ∈ R then α i else Function.extend f (amp d K) 0 i
  have hi : Function.Injective f := slot_injective d K
  have hn (j : I) : f j ∉ R := hf j _
  have hd : Disjoint R T := by
    refine Finset.disjoint_left.mpr fun i hR hT => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hT
    exact hn j hR
  have hr (i : AllMode) (h : i ∈ R) : β i = α i := if_pos h
  have ht (j : I) : β (f j) = amp d K j := by
    rw [show β (f j) = Function.extend f (amp d K) 0 (f j) from if_neg (hn j)]
    exact hi.extend_apply _ _ _
  have hs (i : AllMode) (h : i ∉ R ∪ T) : β i = 0 := by
    rw [show β i = Function.extend f (amp d K) 0 i from
      if_neg (fun hi => h (Finset.mem_union_left _ hi))]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨j, rfl⟩
    exact h (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have split_sum (w : AllMode → ℝ) :
      ∑ i ∈ R ∪ T, ‖β i‖ ^ 2 * w i =
        (∑ i ∈ R, ‖α i‖ ^ 2 * w i) + ∑ j : I, ‖amp d K j‖ ^ 2 * w (f j) := by
    rw [Finset.sum_union hd, Finset.sum_image hi.injOn]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i h => by rw [hr i h])
      (Finset.sum_congr rfl fun j _ => by rw [ht j])
  refine ⟨β, balanced_of_sum hs ?_, hr, hs, ?_⟩
  · intro j
    rw [split_sum]
    exact (congrArg (d j + ·) (cancellation d K j)).trans (add_neg_cancel _)
  · rw [Capped.power_eq_sum hs]
    simpa only [mul_one] using split_sum (fun _ => 1)

/-- No lower bound on the power cost is imposed by the charge of the
specified finite coordinates. Their amplitudes and phases stay fixed. -/
theorem exists_extension (R : Finset AllMode) (α : Labels) {C : ℝ}
    (hC : ∑ i ∈ R, ‖α i‖ ^ 2 < C) :
    ∃ (β : Labels) (T : Finset AllMode), Balanced β ∧ (∀ i ∈ R, β i = α i) ∧
      (∀ i, i ∉ T → β i = 0) ∧ power β < C ∧ T.card ≤ R.card + 3 := by
  obtain ⟨K, hf, hc⟩ := ((fresh R).and
    ((cost_zero (defect R α)).eventually (gt_mem_nhds (sub_pos.mpr hC)))).exists
  obtain ⟨β, hb, hr, hs, hp⟩ := repair R α K hf
  refine ⟨β, _, hb, hr, hs, ?_, ?_⟩
  · rw [hp]
    exact (lt_sub_iff_add_lt'.mp hc)
  · exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (by decide)) _)

#print axioms cancellation
#print axioms cost_zero
#print axioms balanced_of_sum
#print axioms repair
#print axioms exists_extension
end ADM.Quantum.AntiWick.Infinite.Packet.Escape
