import SliceHarmonicClockAverage

/-! # Exact clock threshold even for an input of infinite mean energy -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v : E} {x : ↥(GroupLaw.domain U)} {B c δ ε T a b k C : ℝ}

variable {τ : ℝ}

/-- The time-averaged survival bound is quantitative at any interior
smoothing scale τ. Its prefactor may depend on the entire initial state. -/
theorem Estimate.smoothed_pairs (he : Estimate (2*δ+τ) (T/2-τ) k)
    (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1) (hτ : 0 < τ)
    (h : Event.Pairs U v T δ ε) :
    smoothedReturn U c v τ k ^ 2 + (max 0 (1-2*ε))^2 ≤ 1 := by
  have hret : smoothedReturn U c v τ k ≤ Real.sqrt (1-(max 0 (1-2*ε))^2) := by
    apply he.smoothed hu hl hτ (Real.sqrt_nonneg _)
    intro t ha ht
    exact Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr (h.overlap hu hv ha ht.le))
  obtain ⟨t,ha,ht⟩ := he.lag
  have hnonneg : 0 ≤ 1-(max 0 (1-2*ε))^2 := by
    have hs := h.overlap (t := t) hu hv (by linarith) (by linarith)
    linarith only [hs,sq_nonneg ‖⟪v,U t v⟫_ℂ‖]
  have hh := pow_le_pow_left₀ (by unfold smoothedReturn; positivity) hret 2
  rw [Real.sq_sqrt hnonneg] at hh
  exact le_sub_iff_add_le.mp hh

/-- If the analytic half-plane estimate is available on all positive lag
windows, every fixed unit input has a strictly positive error floor. Neither
a strong derivative nor even a finite energy moment of the input is assumed. -/
theorem state_gap (he : ∀ a b : ℝ, 0 < a → a < b → ∃ k : ℝ, Estimate a b k)
    (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1) (hd : 0 ≤ δ) (hT : 4*δ < T) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, Event.Pairs U v T δ ε → d ≤ ε := by
  have ht := (orbitAverage_tendsto U hu.joint hu.zero v).norm
  have hpos : 0 < ‖v‖ := hv.symm ▸ zero_lt_one
  have hsmall : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ ∧ 2*δ+τ < T/2-τ ∧
      0 < ‖orbitAverage U v τ‖ := by
    have hd' : 0 < (T-4*δ)/4 := by linarith
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd'),
      ht.eventually (lt_mem_nhds hpos)] with τ hp ht' hn
    exact ⟨hp,by have hτ : τ < (T-4*δ)/4 := ht'; linarith only [hτ],hn⟩
  obtain ⟨τ,hτ,hgap,hn⟩ := hsmall.exists
  obtain ⟨k,hk⟩ := he (2*δ+τ) (T/2-τ) (by positivity) hgap
  refine ⟨smoothedReturn U c v τ k ^ 2 / 4,by unfold smoothedReturn; positivity,?_⟩
  intro ε h
  have h' := hk.smoothed_pairs hu hl hv hτ h
  have h₀ : 1-2*ε ≤ max 0 (1-2*ε) := le_max_right _ _
  nlinarith only [h',h₀,sq_nonneg (max 0 (1-2*ε)-1)]

/-- Exact resolution at tolerance δ by an arbitrary event measurement is
possible precisely when always answering zero already suffices. -/
theorem exact_iff (he : ∀ a b : ℝ, 0 < a → a < b → ∃ k : ℝ, Estimate a b k)
    (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1) (hd : 0 ≤ δ) :
    (∃ M : Event.Measurement ℝ E, Event.Reads U M v T δ 0) ↔ T ≤ 4*δ := by
  constructor
  · rintro ⟨M,hM⟩
    by_contra! hT
    obtain ⟨d,hpos,hgap⟩ := state_gap he hu hl hv hd hT
    exact hpos.not_ge (hgap 0 (hM.pairs hu hv))
  · intro hT
    exact ⟨_, (Event.discrete_reads (constantZero E)).mpr (short_exact hu hv hT)⟩

#print axioms Estimate.smoothed_pairs
#print axioms state_gap
#print axioms exact_iff
end ADM.Slice.Confidence.Harmonic
