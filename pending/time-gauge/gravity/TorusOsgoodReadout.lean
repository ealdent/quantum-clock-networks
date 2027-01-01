import TorusOsgoodDynamics

/-! # Concentration on low-energy sets and bounded readouts -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

set_option maxHeartbeats 500000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Law Ω}
  {F U : Ω → ℝ} {δ ε M : ℝ}

def Law.massOf (P : Law Ω) (A : Set Ω) := ∫ z, A.indicator P.weight z ∂P.base

theorem probability_mass (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Set Ω}
    (h : MeasurableSet A) : (probability μ).massOf A = μ.real A := by
  simp [Law.massOf,probability,integral_indicator h]

theorem Law.mass_nonneg (P : Law Ω) (A : Set Ω) : 0 ≤ P.massOf A :=
  integral_nonneg fun z => indicator_nonneg (fun x _ => P.nonneg x) z

theorem Law.markov (hf : P.Admissible F) (hn : ∀ z, 0 ≤ F z)
    {A : Set Ω} (ha : MeasurableSet A) (h : ∀ z ∈ A, δ ≤ F z) :
    δ*P.massOf A ≤ P.mean F := by
  rw [Law.massOf,← integral_const_mul]
  refine integral_mono ((P.finite.indicator ha).const_mul δ) hf ?_
  intro z
  dsimp only
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right (h z hz) (P.nonneg z)
  rw [indicator_of_notMem hz,mul_zero]
  exact mul_nonneg (hn z) (P.nonneg z)

theorem Law.readout (hf : P.Admissible F) (hu : P.Admissible U) (hn : ∀ z, 0 ≤ F z)
    (hδ : 0 < δ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hb : ∀ z, |U z| ≤ M) (h : ∀ z, F z < δ → |U z| ≤ ε) :
    |P.mean U| ≤ M/δ * P.mean F + ε := by
  apply P.affine hf hu hε
  intro z
  rcases lt_or_ge (F z) δ with hz|hz
  · exact (h z hz).trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg hM hδ.le) (hn z)))
  refine (hb z).trans (le_add_of_le_of_nonneg ?_ hε)
  simpa only [div_mul_cancel₀ _ hδ.ne'] using
    mul_le_mul_of_nonneg_left hz (div_nonneg hM hδ.le)

variable {ι : Type*} {L : Filter ι} {μ : ι → ℝ → Law Ω}
  {f u : ι → ℝ → Ω → ℝ} {A : ι → ℝ → Set Ω}

theorem concentrate (he : UniformZero L T (fun j => meanTime (μ j) (f j))) (hδ : 0 < δ)
    (h : ∀ᶠ j in L, ∀ t, |t| ≤ T → (μ j t).Admissible (f j t) ∧
      (∀ z, 0 ≤ f j t z) ∧ MeasurableSet (A j t) ∧ (∀ z ∈ A j t, δ ≤ f j t z)) :
    UniformZero L T (fun j t => (μ j t).massOf (A j t)) := by
  intro ε hε
  filter_upwards [h,he _ (mul_pos hδ hε)] with j hj hl t ht
  obtain ⟨hf,hn,ha,hg⟩ := hj t ht
  rw [abs_of_nonneg (Law.mass_nonneg _ _)]
  exact lt_of_mul_lt_mul_left ((Law.markov hf hn ha hg).trans_lt
    ((le_abs_self _).trans_lt (hl t ht))) hδ.le

/-- The loss can be a signed difference, a squared readout error or its
group average. The same low-energy modulus must work for all times and
all sufficiently advanced packets. -/
theorem readout_limit (he : UniformZero L T (fun j => meanTime (μ j) (f j)))
    (hM : 0 ≤ M)
    (h : ∀ᶠ j in L, ∀ t, |t| ≤ T → (μ j t).Admissible (f j t) ∧
      (μ j t).Admissible (u j t) ∧ (∀ z, 0 ≤ f j t z) ∧ ∀ z, |u j t z| ≤ M)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ j in L, ∀ t, |t| ≤ T → ∀ z, f j t z < δ → |u j t z| ≤ ε) :
    UniformZero L T (fun j => meanTime (μ j) (u j)) := by
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := hc (ε/2) (half_pos hε)
  have hk : 0 < (M+1)/δ := by positivity
  filter_upwards [h,hU,he _ (div_pos (half_pos hε) hk)] with j hj hUj hfj t ht
  obtain ⟨hf,hu,hn,hb⟩ := hj t ht
  have e := Law.readout hf hu hn hδ (half_pos hε).le hM hb (hUj t ht)
  have l := (lt_div_iff₀' hk).mp ((le_abs_self _).trans_lt (hfj t ht))
  have r := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (show M ≤ M+1 by linarith) hδ.le) ((μ j t).positive hn)
  exact e.trans_lt (by have he' := r.trans_lt l; linarith)

#print axioms Law.markov
#print axioms Law.readout
#print axioms concentrate
#print axioms readout_limit
end ADM.Quantum.Osgood
