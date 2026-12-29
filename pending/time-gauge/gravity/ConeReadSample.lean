import ConeReadTrials

/-! # Reading log volume from repeatedly sampled positions

One position provides a bit at every cut. No independence between
cuts is assumed. The risk guarantee is uniform over the calibrated
range, and all compatible volumes obey the same accuracy bound. -/
noncomputable section
namespace ADM.Cone.Volume.Read
open MeasureTheory Set
set_option maxHeartbeats 950000

variable {Ω : Type*} {N : ℕ}

/-- Positions to the right of the rational threshold, one event per draw. -/
def above (X : Fin N → Ω → ℝ) (r : ℚ) (i : Fin N) : Set Ω := {ω | (r:ℝ) < X i ω}

def frequencies (X : Fin N → Ω → ℝ) (ω : Ω) (r : ℚ) : ℝ :=
  Trials.average (above X r) ω

def Test.risk (T : Test) (N : ℕ) : ℝ :=
  (T.cuts.card:ℝ)/(4 * (N:ℝ) * (T.tol:ℝ)^2)

variable {T : Test} {Ψ : Field} {V δ : ℝ} {K : Set ℝ}

theorem Test.tol_pos (T : Test) : (0:ℝ) < T.tol := by exact_mod_cast T.pos

/-- Cap the risk for every sample size above the displayed real bound. -/
theorem Test.risk_le (T : Test) {ρ : ℝ} (hr : 0 < ρ) (hn : 0 < N)
    (h : (T.cuts.card:ℝ)/(4 * (T.tol:ℝ)^2 * ρ) ≤ (N:ℝ)) :
    T.risk N ≤ ρ := by
  have he := T.tol_pos
  have h' := (div_le_iff₀ (by positivity : 0 < 4 * (T.tol:ℝ)^2 * ρ)).mp h
  unfold risk
  apply (div_le_iff₀ (by positivity)).mpr
  exact h'.trans_eq (by ring)

theorem Test.sample_size (T : Test) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ n : ℕ, 0 < n ∧ ∀ N : ℕ, n ≤ N → T.risk N ≤ ρ := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((T.cuts.card:ℝ)/(4 * (T.tol:ℝ)^2 * ρ))
  have hn' : 0 < n := by
    have hh : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast hh
  refine ⟨n,hn',fun N hN => T.risk_le hr (hn'.trans_le hN) (hn.le.trans ?_)⟩
  exact_mod_cast hN

variable [MeasurableSpace Ω] {μ : Measure Ω} {X : Fin N → Ω → ℝ}

/-- Only the events actually used need be measurable. For each cut,
the marginals are the proposed conditional probabilities and the
joint probabilities of two distinct draws are their products. -/
def Test.Sampling (T : Test) (Ψ : Field) (V : ℝ) (μ : Measure Ω)
    (X : Fin N → Ω → ℝ) : Prop :=
  ∀ r ∈ T.cuts, Trials.Bernoulli μ (above X r) (tail (slice Ψ V) r)

theorem Test.Sampling.measurable (hs : T.Sampling Ψ V μ X) :
    MeasurableSet {ω | T.Fits Ψ V (frequencies X ω)} := by
  have h : {ω | T.Fits Ψ V (frequencies X ω)} =
      ⋂ r ∈ T.cuts, {ω | |tail (slice Ψ V) r - frequencies X ω r| ≤ (T.tol:ℝ)} := by
    ext ω
    simp [Fits]
  rw [h]
  refine T.cuts.measurableSet_biInter fun r hr => ?_
  exact measurableSet_le
    (continuous_abs.measurable.comp
      (measurable_const.sub (Trials.average_measurable (hs r hr).measurable))) measurable_const

variable [IsProbabilityMeasure μ]

theorem Test.Sampling.error_bound (hs : T.Sampling Ψ V μ X) (hN : 0 < N) :
    μ.real {ω | ¬ T.Fits Ψ V (frequencies X ω)} ≤ T.risk N := by
  let bad := fun r : ℚ => {ω | (T.tol:ℝ) < |tail (slice Ψ V) r - frequencies X ω r|}
  have h : {ω | ¬ T.Fits Ψ V (frequencies X ω)} = ⋃ r ∈ T.cuts, bad r := by
    ext ω
    simp [Fits,bad]
  rw [h]
  refine (measureReal_biUnion_finset_le T.cuts bad).trans ?_
  calc
    _ ≤ ∑ _r ∈ T.cuts, 1/(4 * (N:ℝ) * (T.tol:ℝ)^2) :=
      Finset.sum_le_sum fun r hr => (hs r hr).error_bound hN T.tol_pos
    _ = T.risk N := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, risk]

/-- With high probability, the true volume fits and every fit in K
is accurate in log volume. An empty compatible set cannot count as
a successful reading. -/
theorem Test.Resolves.reliable (ht : T.Resolves Ψ K δ) (hV : V ∈ K)
    (hs : T.Sampling Ψ V μ X) (hN : 0 < N) :
    1 - T.risk N ≤ μ.real {ω | T.Fits Ψ V (frequencies X ω) ∧
      ∀ W ∈ K, T.Fits Ψ W (frequencies X ω) → |Real.log V - Real.log W| < δ} := by
  have h : {ω | T.Fits Ψ V (frequencies X ω) ∧
      ∀ W ∈ K, T.Fits Ψ W (frequencies X ω) → |Real.log V - Real.log W| < δ} =
      {ω | T.Fits Ψ V (frequencies X ω)} :=
    Set.ext fun _ => ⟨And.left,fun hf => ⟨hf, fun _ hW => ht.close hV hW hf⟩⟩
  rw [h]
  have he : μ.real {ω | T.Fits Ψ V (frequencies X ω)}ᶜ ≤ T.risk N := hs.error_bound hN
  rw [measureReal_compl hs.measurable, measureReal_univ_eq_one] at he
  linarith

#print axioms Test.sample_size
#print axioms Test.Sampling.measurable
#print axioms Test.Sampling.error_bound
#print axioms Test.Resolves.reliable
end ADM.Cone.Volume.Read
