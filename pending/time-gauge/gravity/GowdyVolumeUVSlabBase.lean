import GowdyVolumeUVLawStrong

/-! # Momentum support for an entire time interval

A single countable dense set of pairs tests the Lipschitz bound. Each
packet is the projection onto one of the resulting measurable windows,
so the restrictions preserve support and hold at all times at once.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVSlab
open MeasureTheory Filter History Set TopologicalSpace
open ArealWindow (event event_ae event_le)
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 3100
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E]
variable {F : ℝ → ℝ → E} {L U : ℝ}

def window (F : ℝ → ℝ → E) (L U : ℝ) (N : ℕ) : Set ℝ :=
  {k | ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ‖F b k - F c k‖ ≤ (N:ℝ) * |b-c|}

theorem window_measurable (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k)) (L U : ℝ) (N : ℕ) :
    MeasurableSet (window F L U N) := by
  let I := Icc L U
  obtain ⟨S,hS,hd⟩ := exists_countable_dense (I × I)
  let P (p : I × I) (k : ℝ) := ‖F p.1.val k - F p.2.val k‖ ≤ (N:ℝ) * |p.1.val-p.2.val|
  have he : window F L U N = ⋂ p ∈ S, {k | P p k} := by
    ext k
    constructor
    · intro hk
      exact mem_iInter₂.mpr fun p _ => hk _ p.1.property _ p.2.property
    intro hk b hb c hcc
    have hs : S ⊆ {p | P p k} := fun p hp => mem_iInter₂.mp hk p hp
    have h₁ : Continuous (fun p : I × I => p.1.val) := continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun p : I × I => p.2.val) := continuous_subtype_val.comp continuous_snd
    have hclosed : IsClosed {p | P p k} :=
      isClosed_le (((hc k).comp h₁).sub ((hc k).comp h₂)).norm
        (continuous_const.mul (h₁.sub h₂).abs)
    exact closure_minimal hs hclosed (hd (⟨b,hb⟩,⟨c,hcc⟩))
  rw [he]
  exact MeasurableSet.biInter hS fun p _ =>
    measurableSet_le ((hm p.1.val).sub (hm p.2.val)).norm.measurable measurable_const

theorem window_eventually
    (hd : ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖F b k - F c k‖ ≤ C * |b-c|) :
    ∀ᵐ k : ℝ, ∀ᶠ N : ℕ in atTop, k ∈ window F L U N := by
  filter_upwards [hd] with k hk
  obtain ⟨C,hC⟩ := hk
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with N hN
  intro b hb c hc
  exact (hC b hb c hc).trans (mul_le_mul_of_nonneg_right hN (abs_nonneg _))

/-- A single exceptional set suffices for every cutoff and every pair of times. -/
theorem packets_uniform (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖F b k - F c k‖ ≤ C * |b-c|) (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      ∀ᵐ k : ℝ, ∀ N : ℕ, g N k ≠ 0 → f k ≠ 0 ∧ k ∈ window F L U N := by
  let hS := window_measurable hm hc L U
  let g (N : ℕ) : Weyl.H := event (hS N) f
  have he : ∀ᵐ k : ℝ, ∀ N : ℕ, g N k = (window F L U N).indicator ⇑f k :=
    ae_all_iff.mpr fun N => event_ae (hS N) f
  refine ⟨g, ?_, ?_⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine VolumeUVLaw.strong_of_fibre (Y := g) (Z := fun _ => f) (f := f)
      (fun _ => ae_of_all _ fun _ => rfl)
      (fun N => pow_le_pow_left₀ (norm_nonneg _) (event_le (hS N) f) 2) ?_
    filter_upwards [window_eventually hd,he] with k hk hke
    apply tendsto_const_nhds.congr'
    filter_upwards [hk] with N hN
    simp only [hke N,indicator_of_mem hN,sub_self,norm_zero]
  filter_upwards [he] with k hk N hne
  by_cases h : k ∈ window F L U N
  · rw [hk,indicator_of_mem h] at hne
    exact ⟨hne,h⟩
  exact (hne ((hk N).trans (indicator_of_notMem h _))).elim

theorem packets_support (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖F b k - F c k‖ ≤ C * |b-c|) (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      (∀ N : ℕ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ∀ᵐ k : ℝ, g N k ≠ 0 →
        ‖F b k - F c k‖ ≤ (N:ℝ) * |b-c|) ∧
      (∀ N : ℕ, ∀ᵐ k : ℝ, f k = 0 → g N k = 0) := by
  obtain ⟨g,hg,he⟩ := packets_uniform hm hc hd f
  refine ⟨g,hg,?_,?_⟩
  · intro N b hb c hcc
    filter_upwards [he] with k hk hn using (hk N hn).2 b hb c hcc
  intro N
  filter_upwards [he] with k hk hz
  exact Classical.byContradiction fun hn => (hk N hn).1 hz

theorem packets (hm : ∀ b, StronglyMeasurable (F b))
    (hc : ∀ k, Continuous (fun b => F b k))
    (hd : ∀ᵐ k : ℝ, ∃ C : ℝ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      ‖F b k - F c k‖ ≤ C * |b-c|) (f : Weyl.H) :
    ∃ g : ℕ → Weyl.H, Tendsto g atTop (𝓝 f) ∧
      ∀ N : ℕ, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U, ∀ᵐ k : ℝ, g N k ≠ 0 →
        ‖F b k - F c k‖ ≤ (N:ℝ) * |b-c| := by
  obtain ⟨g,hg,hbound,_⟩ := packets_support hm hc hd f
  exact ⟨g,hg,hbound⟩

#print axioms window
#print axioms window_measurable
#print axioms window_eventually
#print axioms packets_uniform
#print axioms packets_support
#print axioms packets

end ADM.Gowdy.VolumeUVSlab
