import TorusGravitonHistoryWeak

/-! # Reliable bin membership and a uniform event estimate -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.History
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1300000

open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End vacuum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum rate)
open Sample (Hilbert)
variable {s c a r t h ε δ : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

variable {q : ℝ → Experiment} {μ : Measure ℝ} {B V : Set ℝ}


/-- Scale and decoded reading disagree about membership of B. -/
def mismatch (B : Set ℝ) : Set (ℝ × ℝ) :=
  (Prod.fst ⁻¹' B \ Prod.snd ⁻¹' B) ∪ (Prod.snd ⁻¹' B \ Prod.fst ⁻¹' B)

theorem mismatch_meas (hb : MeasurableSet B) : MeasurableSet (mismatch B) :=
  ((measurable_fst hb).diff (measurable_snd hb)).union
    ((measurable_snd hb).diff (measurable_fst hb))

private theorem mismatch_cont (ht : t ∉ frontier B) :
    ContinuousAt (fun y => (mismatch B).indicator (fun _ => (1:ℝ)) (t,y)) t := by
  apply (continuousAt_const (y:=(0:ℝ))).congr
  by_cases h : t ∈ B
  · have hnt : t ∈ interior B := by
      by_contra hn
      exact ht ⟨subset_closure h,hn⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hnt] with y hy
    simp [mismatch,h,hy]
  · have hnt : t ∈ interior Bᶜ := by
      rw [interior_compl]
      exact fun hc => ht ⟨hc,fun hi => h (interior_subset hi)⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hnt] with y hy
    simp [mismatch,h,show y ∉ B from hy]

theorem Concentrates.mismatch_zero [IsProbabilityMeasure μ] (p : Concentrates μ q)
    (hb : MeasurableSet B) (hf : μ (frontier B) = 0) :
    Tendsto (fun h => ((q h).joint μ).real (mismatch B)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let g := (mismatch B).indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator (mismatch_meas hb)
  have h1 (x) : |g x| ≤ 1 := by
    unfold g
    by_cases hx : x ∈ mismatch B <;> simp [hx]
  have hf' : ∀ᵐ t ∂μ, t ∉ frontier B := by
    rw [ae_iff]; simpa using hf
  have hc := p.diagonal hg h1 (hf'.mono fun _ h => mismatch_cont h)
  have h0 (t : ℝ) : g (t,t) = 0 := by
    by_cases h : t ∈ B <;> simp [g,mismatch,h]
  simp only [h0,integral_zero] at hc
  refine hc.congr' ?_
  filter_upwards with h
  rw [show g = _ from rfl,integral_indicator (mismatch_meas hb),setIntegral_const,smul_eq_mul,
    mul_one]

theorem Experiment.Valid.bin_error [IsProbabilityMeasure μ] {Q : Experiment}
    (v : Q.Valid) (hb : MeasurableSet B) (hv : MeasurableSet V) :
    |(Q.joint μ).real (V ×ˢ B) - μ.real (V ∩ B)| ≤ (Q.joint μ).real (mismatch B) := by
  let ν := Q.joint μ
  letI : IsProbabilityMeasure ν := v.joint_probability
  let U : Set (ℝ × ℝ) := Prod.fst ⁻¹' (V ∩ B)
  have he : ν.real U = μ.real (V ∩ B) := by
    change ((Q.joint μ) (Prod.fst ⁻¹' (V ∩ B))).toReal = _
    rw [← Measure.map_apply measurable_fst (hv.inter hb),v.first]
    rfl
  have sub₁ : V ×ˢ B ⊆ U ∪ mismatch B := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : x ∈ B
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr (Or.inr ⟨hy,h⟩)
  have sub₂ : U ⊆ V ×ˢ B ∪ mismatch B := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases h : y ∈ B
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr (Or.inl ⟨hy,h⟩)
  have h₁ := (measureReal_mono (μ:=ν) sub₁).trans (measureReal_union_le _ _)
  have h₂ := (measureReal_mono (μ:=ν) sub₂).trans (measureReal_union_le _ _)
  change |ν.real _ - μ.real _| ≤ ν.real _
  rw [← he,abs_le]
  constructor <;> linarith

#print axioms Concentrates.mismatch_zero
#print axioms Experiment.Valid.bin_error

end ADM.Quantum.Osgood.Pair.History
