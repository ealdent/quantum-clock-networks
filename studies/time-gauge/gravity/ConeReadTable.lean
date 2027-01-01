import ConeReadSample

/-! # Finite rational lookup table

For fixed N, the data reduce to one integer between zero and N per cut.
An existential calibration at half the target resolution gives a table
with rational outputs, fixed before the unknown volume and the draws. -/
noncomputable section
namespace ADM.Cone.Volume.Read
open KG MeasureTheory Set
set_option maxHeartbeats 950000

namespace Test

abbrev Counts (T : Test) (N : ℕ) := ↥T.cuts → Fin (N+1)

theorem counts_card (T : Test) (N : ℕ) : Fintype.card (T.Counts N) = (N+1)^T.cuts.card := by
  simp [Counts]

variable {Ω : Type*} {N : ℕ} {T : Test} {Ψ : Field} {V δ : ℝ} {K : Set ℝ}

def observe (T : Test) (X : Fin N → Ω → ℝ) (ω : Ω) : T.Counts N := fun r =>
  ⟨(Finset.univ.filter fun i => (r.val:ℝ) < X i ω).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le Finset.univ (fun i => (r.val:ℝ) < X i ω))⟩

theorem count_eq (T : Test) (X : Fin N → Ω → ℝ) (ω : Ω) (r : T.cuts) :
    frequencies X ω r = ((T.observe X ω r).val:ℝ) / (N:ℝ) := by
  unfold frequencies Trials.average Trials.hit above observe
  simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply, Finset.sum_boole]

def Compatible (Ψ : Field) (V : ℝ) (C : T.Counts N) : Prop :=
  ∀ r : T.cuts, |tail (slice Ψ V) r - ((C r).val:ℝ) / (N:ℝ)| ≤ (T.tol:ℝ)

theorem compatible_observe {X : Fin N → Ω → ℝ} {ω : Ω}
    (hf : T.Fits Ψ V (frequencies X ω)) : Compatible Ψ V (T.observe X ω) := by
  intro r
  rw [← count_eq]
  exact hf r r.property

def Accurate (Ψ : Field) (K : Set ℝ) (δ : ℝ) (D : T.Counts N → ℚ) : Prop :=
  ∀ V ∈ K, ∀ C, Compatible Ψ V C → |Real.log V - (D C:ℝ)| < δ

theorem Resolves.table (ht : T.Resolves Ψ K (δ/2)) (hd : 0 < δ) (N : ℕ) :
    ∃ D : T.Counts N → ℚ, Accurate Ψ K δ D := by
  classical
  have cell (C : T.Counts N) :
      ∃ d : ℚ, ∀ V ∈ K, Compatible Ψ V C → |Real.log V - (d:ℝ)| < δ := by
    by_cases h : ∃ W ∈ K, Compatible Ψ W C
    · obtain ⟨W,hW,hc⟩ := h
      obtain ⟨d,hd₁,hd₂⟩ := exists_rat_btwn (show Real.log W - δ/2 < Real.log W + δ/2 by linarith)
      refine ⟨d,fun V hV hv => ?_⟩
      let data := fun r : ℚ => if hr : r ∈ T.cuts then ((C ⟨r,hr⟩).val:ℝ)/(N:ℝ) else 0
      have fit (u : ℝ) (hu : Compatible Ψ u C) : T.Fits Ψ u data := by
        intro r hr
        simpa only [data, dif_pos hr] using hu ⟨r,hr⟩
      obtain ⟨ha,hb⟩ := abs_lt.mp (ht.close hV hW (fit V hv) (fit W hc))
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · exact ⟨0,fun V hV hv => (h ⟨V,hV,hv⟩).elim⟩
  choose D hD using cell
  exact ⟨D,fun V hV C => hD C V hV⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : Fin N → Ω → ℝ}

theorem Sampling.measurable_counts (hs : T.Sampling Ψ V μ X) (hN : 0 < N)
    (A : Set (T.Counts N)) : MeasurableSet {ω | T.observe X ω ∈ A} := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  have h : {ω | T.observe X ω ∈ A} = ⋃ C ∈ A, {ω | T.observe X ω = C} := by
    ext ω
    simp
  rw [h]
  refine MeasurableSet.biUnion (Set.to_countable A) fun C _ => ?_
  have hc : {ω | T.observe X ω = C} =
      ⋂ r : T.cuts, {ω | frequencies X ω r = ((C r).val:ℝ) / (N:ℝ)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, count_eq, div_left_inj' hn,
      Nat.cast_inj, Fin.val_inj, funext_iff]
  rw [hc]
  refine MeasurableSet.iInter fun r => ?_
  exact (Trials.average_measurable (hs r r.property).measurable) (measurableSet_eq)

theorem Accurate.reliable [IsProbabilityMeasure μ] {D : T.Counts N → ℚ}
    (ha : Accurate Ψ K δ D) (hV : V ∈ K) (hs : T.Sampling Ψ V μ X) (hN : 0 < N) :
    MeasurableSet {ω | |Real.log V - (D (T.observe X ω):ℝ)| < δ} ∧
    1 - T.risk N ≤ μ.real {ω | |Real.log V - (D (T.observe X ω):ℝ)| < δ} := by
  refine ⟨hs.measurable_counts hN {C | |Real.log V - (D C:ℝ)| < δ},?_⟩
  have he : μ.real {ω | T.Fits Ψ V (frequencies X ω)}ᶜ ≤ T.risk N := hs.error_bound hN
  rw [measureReal_compl hs.measurable, measureReal_univ_eq_one] at he
  refine le_trans (b := μ.real {ω | T.Fits Ψ V (frequencies X ω)}) (by linarith) ?_
  exact measureReal_mono fun _ hf => ha V hV _ (compatible_observe hf)

#print axioms counts_card
#print axioms Resolves.table
#print axioms Sampling.measurable_counts
#print axioms Accurate.reliable
end Test
end ADM.Cone.Volume.Read
