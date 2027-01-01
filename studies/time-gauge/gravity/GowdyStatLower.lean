import GowdyStat

/-! # A finite-copy lower bound even with all modes available

For any two observation times, let b be the mass of the intersection
of the two one-draw probability measures. Their finite powers contain
a common measure of mass b^N. For disjoint error tolerances the sum of
the two failure probabilities is therefore at least b^N.
-/
noncomputable section
namespace ADM.Gowdy.UV.Stat
open Real MeasureTheory ProbabilityTheory Set Filter ADM.Quantum.HJ
open scoped Topology NNReal
set_option maxHeartbeats 1150000


variable {s t r u δ : ℝ} {N : ℕ}

theorem draws_ac (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (N : ℕ) :
    draws s t N ≪ draws r u N := by
  letI := bothY_probability s t
  letI := bothY_probability r u
  have hp : bothY s t ≪ bothY r u := (y_ac hs ht hr hu).prod (y_ac hs ht hr hu)
  unfold draws
  induction N with
  | zero => rw [Measure.pi_of_empty _,Measure.pi_of_empty _]
  | succ N ih =>
    rw [← (measurePreserving_piFinSuccAbove
      (fun _ : Fin (N+1) => bothY s t) 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove
      (fun _ : Fin (N+1) => bothY r u) 0).symm.map_eq]
    exact (hp.prod ih).map (MeasurableEquiv.measurable _)

theorem no_exact_finite {α : Type*} (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (read : Data N → α) {a b : α}
    (h : ∀ᵐ ω ∂draws s t N, read ω = a) (g : ∀ᵐ ω ∂draws r u N, read ω = b) :
    a = b := by
  obtain ⟨_,h₁,h₂⟩ := (h.and ((draws_ac hs ht hr hu N).ae_le g)).exists
  exact h₁.symm.trans h₂

private theorem copies_mono {μ ν : Measure Paired} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) (N : ℕ) :
    Measure.pi (fun _ : Fin N => μ) ≤ Measure.pi (fun _ : Fin N => ν) := by
  induction N with
  | zero => rw [Measure.pi_of_empty _,Measure.pi_of_empty _]
  | succ N ih =>
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => μ) 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove (fun _ : Fin (N+1) => ν) 0).symm.map_eq]
    refine Measure.map_mono (Measure.le_iff.mpr ?_) (MeasurableEquiv.measurable _)
    intro A hA
    rw [Measure.prod_apply hA,Measure.prod_apply hA]
    exact lintegral_mono' h (fun x => ih _)

/-- One-draw overlap of the full paired laws. -/
def overlap (s t r u : ℝ) : ℝ := (bothY s t ⊓ bothY r u).real univ

theorem overlap_pos (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) :
    0 < overlap s t r u := by
  letI := bothY_probability s t
  haveI : NeZero (bothY s t ⊓ bothY r u) := by
    constructor
    intro he
    have hm : bothY s t ⟂ₘ bothY r u := Measure.mutuallySingular_iff_disjoint.mpr
      (disjoint_iff.mpr he)
    exact NeZero.ne (bothY s t) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
      ((y_ac hs ht hr hu).prod (y_ac hs ht hr hu)) hm)
  letI : IsFiniteMeasure (bothY s t ⊓ bothY r u) := isFiniteMeasure_of_le _ inf_le_left
  exact measureReal_univ_pos

theorem overlap_le (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u) (n : ℕ) :
    overlap s t r u + |signal s t n - signal r u n| ≤ 1 := by
  letI := bothY_probability s t
  letI := bothY_probability r u
  let μ := bothY s t ⊓ bothY r u
  have hm : μ ≤ bothY s t := inf_le_left
  have hn : μ ≤ bothY r u := inf_le_right
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hm
  have ha : μ.real (hit n) ≤ (bothY s t).real (hit n) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hm _)
  have hb : μ.real (hit n) ≤ (bothY r u).real (hit n) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hn _)
  have hc : μ.real (hit n)ᶜ ≤ (bothY s t).real (hit n)ᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hm _)
  have hd : μ.real (hit n)ᶜ ≤ (bothY r u).real (hit n)ᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hn _)
  rw [measureReal_compl (hit_measurable n),measureReal_compl (hit_measurable n)] at hc hd
  rw [measureReal_univ_eq_one (μ := bothY s t)] at hc
  rw [measureReal_univ_eq_one (μ := bothY r u)] at hd
  rw [← hit_probability hs ht,← hit_probability hr hu]
  change μ.real univ + _ ≤ _
  exact (le_sub_iff_add_le'.mp (abs_le.mpr ⟨by linarith,by linarith⟩))

/-- This applies even to readers using every mode of every draw. -/
theorem finite_lower (s t r u : ℝ) (read : Data N → ℝ)
    (hsep : 2*δ ≤ |log t-log u|) :
    overlap s t r u ^ N ≤
      (draws s t N).real {ω | δ ≤ |log t-read ω|} +
      (draws r u N).real {ω | δ ≤ |log u-read ω|} := by
  letI := bothY_probability s t
  letI := bothY_probability r u
  let μ := bothY s t ⊓ bothY r u
  letI : IsFiniteMeasure μ := isFiniteMeasure_of_le (bothY s t) inf_le_left
  let νN := Measure.pi (fun _ : Fin N => μ)
  have hm : νN ≤ draws s t N := copies_mono inf_le_left N
  have hn : νN ≤ draws r u N := copies_mono inf_le_right N
  let A := {ω | δ ≤ |log t-read ω|}
  let B := {ω | δ ≤ |log u-read ω|}
  have he : A ∪ B = univ := by
    refine eq_univ_of_forall fun ω => ?_
    change δ ≤ |log t-read ω| ∨ δ ≤ |log u-read ω|
    by_contra! h
    have hx := abs_sub_le (log t) (read ω) (log u)
    rw [abs_sub_comm (read ω)] at hx
    linarith [h.1,h.2]
  have hp : νN.real univ = overlap s t r u ^ N := by
    simp [νN,μ,overlap,measureReal_def,Measure.pi_univ,ENNReal.toReal_pow]
  rw [← hp,← he]
  exact (measureReal_union_le A B).trans (add_le_add
    (ENNReal.toReal_mono (measure_ne_top _ _) (hm A))
    (ENNReal.toReal_mono (measure_ne_top _ _) (hn B)))

theorem finite_floor (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (hsep : 2*δ ≤ |log t-log u|) (N : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ read : Data N → ℝ,
      b ≤ max ((draws s t N).real {ω | δ ≤ |log t-read ω|})
        ((draws r u N).real {ω | δ ≤ |log u-read ω|}) := by
  refine ⟨overlap s t r u ^ N / 2,half_pos (pow_pos (overlap_pos hs ht hr hu) N),fun read => ?_⟩
  have he := finite_lower s t r u read hsep
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (he.trans (by rw [mul_two]; exact add_le_add (le_max_left _ _) (le_max_right _ _)))

#print axioms draws_ac
#print axioms no_exact_finite
#print axioms overlap_pos
#print axioms overlap_le
#print axioms finite_lower
#print axioms finite_floor
end ADM.Gowdy.UV.Stat
