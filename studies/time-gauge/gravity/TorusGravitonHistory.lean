import TorusGravitonHistoryReference

/-! # A joint relational clock on one group-averaged graviton history -/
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

variable {A : ℝ → End}

/-- The second marginal is implemented by the finite clock-only POVM.
The sum includes every output label in B, including coincident decoded values. -/
theorem clock_event (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h)
    {B : Set ℝ} (hb : MeasurableSet B) [DecidablePred (fun i => grid a h i ∈ B)] :
    ((law β ρ w A h).map Prod.snd).real B =
      ∑ i ∈ Finset.univ.filter (fun i => grid a h i ∈ B),
        (⟪launch β ρ w h,(flow β ρ w h).observable 0
          (averaged (flow β ρ w h) (uniform a) (meter A h i)) (launch β ρ w h)⟫_ℂ).re := by
  have e : ((law β ρ w A h).map Prod.snd).real B =
      (law β ρ w A h).real (univ ×ˢ B) := by
    rw [Measure.real_def,Measure.map_apply measurable_snd hb,univ_prod]
    rfl
  rw [e,law_born p hh (MeasurableSet.univ.prod hb),record_output]
  simp only [observable_inner,← Sample.ev_eq,map_sum]

/-- The record is a single joint POVM with no specified query time. -/
structure Relational (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (A : ℝ → End) : Prop where
  query : ∀ h > 0, ∀ t : ℝ, Physical (flow β ρ w h) t (meter A h)
  clock : ∀ h > 0, Physical (flow β ρ w h) 0 (fun i =>
    averaged (flow β ρ w h) (uniform a) (meter A h i))
  joint : ∀ h > 0, JointPOVM (flow β ρ w h) (uniform a) (grid a h) (meter A h)
  probability : ∀ h > 0, IsProbabilityMeasure (law β ρ w A h)
  born : ∀ h > 0, ∀ B : Set (ℝ × ℝ), MeasurableSet B →
    (law β ρ w A h).real B = (⟪launch β ρ w h,(flow β ρ w h).observable 0
        (record (flow β ρ w h) (uniform a) (grid a h) (meter A h) B)
        (launch β ρ w h)⟫_ℂ).re
  prior : ∀ h > 0, (law β ρ w A h).map Prod.fst = uniform a
  accurate : ∀ ε > 0, Tendsto (fun h => (law β ρ w A h).real (miss ε))
    (𝓝[>] (0:ℝ)) (𝓝 0)
  diagonal : ∀ (g : ℝ × ℝ → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
    Tendsto (fun h => ∫ z, g z ∂law β ρ w A h) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, g (t,t) ∂uniform a))
  marginal : ∀ (f : ℝ → ℝ) (M : ℝ), Continuous f → (∀ x, |f x| ≤ M) →
    Tendsto (fun h => ∫ y, f y ∂(law β ρ w A h).map Prod.snd)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t, f t ∂uniform a))
  bins : ∀ l r : ℝ, -a ≤ l → r ≤ a → l < r → BinLaw a l r (law β ρ w A)

theorem relational (p : Sample.Reads a A (state β ρ w)) : Relational β ρ w A where
  query _ hh := slice_povm p hh
  clock _ hh := clock_povm p hh
  joint _ hh := law_povm p hh
  probability _ hh := law_prob p hh
  born _ hh _ hb := law_born p hh hb
  prior _ hh := law_first p hh
  accurate _ he := law_miss p he
  diagonal _ _ hg hb := law_weak p hg hb
  marginal _ _ hf hb := law_marginal p hf hb
  bins _ _ hl hr hlr := law_bin p hl hr hlr

theorem exists_relational
    (hp : ∃ A, Sample.Reads a A (state β ρ w)) :
    ∃ A, Sample.Reads a A (state β ρ w) ∧ Relational β ρ w A := by
  obtain ⟨A,p⟩ := hp
  exact ⟨A,p,relational p⟩

#print axioms clock_event
#print axioms relational
#print axioms exists_relational

end ADM.Quantum.Osgood.Pair.History
