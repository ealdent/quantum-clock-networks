import SliceLinearSharpLower

/-! # Uniform impossibility for corrected exact generators -/
noncomputable section
namespace ADM.Slice.Accuracy.Duplicate
open Pair Cone
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {u ε : ℝ}

open Filter Set
open scoped Topology
variable {ι : Type} [Fintype ι] {F : ι → Frame} {a b c : ι}

/-- All sufficiently small tolerances allow a measurement passing every test
in the list, simultaneously for all h and starting labels. Every legal exact
repair at any nonzero h has a fine outcome missing the proposed tolerance. -/
theorem no_better (hbc : b ≠ c) (hdup : Label F b = Label F c)
    (hdiff : Label F a ≠ Label F b) (d : Finset (Test F))
    {ω : ℝ → ℝ} (hw : Tendsto (fun δ => ω δ / Real.sqrt δ) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ D : Device ι, (∀ i₀ h, Accurate d D i₀ h δ) ∧
      ∀ R : ι → Op D.H, (∀ i, IsSelfAdjoint (R i)) →
        (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) → (∑ i, R i = 1) →
        ∀ i₀ h, h ≠ 0 → Ensemble.Exact F i₀ R h → ∃ i, ω δ < ‖R i - D.effect i‖ := by
  obtain ⟨k,hk,hk'⟩ := square_root hbc hdup hdiff d
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    hw.eventually (gt_mem_nhds hk)] with δ hδ hd hw'
  have hp : 0 < δ := hδ
  obtain ⟨D,ha,-,he⟩ := hk' δ hp hd.le
  refine ⟨D,ha,?_⟩
  intro R hr hpos ht i₀ h hh heq
  have hc := (Cone.exact_iff hr hpos ht hh).mp heq
  obtain ⟨i,hi⟩ := he R (effect_norm hr hpos ht _) hc
  exact ⟨i,lt_of_lt_of_le ((div_lt_iff₀ (Real.sqrt_pos.mpr hp)).mp hw') hi⟩

theorem no_lipschitz (hbc : b ≠ c) (hdup : Label F b = Label F c)
    (hdiff : Label F a ≠ Label F b) (d : Finset (Test F)) (C : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ D : Device ι, (∀ i₀ h, Accurate d D i₀ h δ) ∧
      ∀ R : ι → Op D.H, (∀ i, IsSelfAdjoint (R i)) →
        (∀ i x, 0 ≤ (⟪x,R i x⟫_ℂ).re) → (∑ i, R i = 1) →
        ∀ i₀ h, h ≠ 0 → Ensemble.Exact F i₀ R h → ∃ i, C*δ < ‖R i - D.effect i‖ := by
  apply no_better hbc hdup hdiff d (ω:=fun δ => C*δ)
  have hi : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun δ => C * Real.sqrt δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hi.sqrt.const_mul C)
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hp : 0 < δ := hδ
  rw [eq_div_iff (Real.sqrt_pos.mpr hp).ne',mul_assoc,← sq,Real.sq_sqrt hp.le]

/-- The minimal duplicating geometry has one singleton and two copies
of the other frame. Its common open patch is unchanged. -/
def three (G : Bool → Frame) : Idx → Frame
  | none => G false
  | some _ => G true

theorem three_distinct {G : Bool → Frame} (hG : Label G false ≠ Label G true) :
    Label (three G) none ≠ Label (three G) (some true) := by
  intro he
  apply hG
  funext z
  have hz : z.val ∈ Multi.common (three G) := by
    rintro (_|b)
    · exact z.property false
    exact z.property true
  exact congrFun he ⟨z.val,hz⟩

#print axioms no_better
#print axioms no_lipschitz
#print axioms three_distinct
end ADM.Slice.Accuracy.Duplicate
