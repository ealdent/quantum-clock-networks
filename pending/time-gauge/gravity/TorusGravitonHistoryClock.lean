import TorusGravitonHistoryConditional
import TorusGravitonHistoryJoint

/-! # The fixed physical history and its joint readout, with the actual clipped dynamics -/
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

variable {A : ℝ → End} {μ : Measure ℝ}

abbrev grid (a h : ℝ) := Sample.reading a (Sample.resolution h)
abbrev meter (A : ℝ → End) (h : ℝ) := Sample.measurement (A h) (Sample.resolution h)

def trial (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (A : ℝ → End) (h : ℝ) :=
  result (flow β ρ w h) (grid a h) (meter A h) (launch β ρ w h)

theorem trial_valid (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) :
    (trial β ρ w A h).Valid :=
  valid_result _ _ (p.valid h hh) (launch_unit _ _ _ _)

theorem trial_tail (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (A : ℝ → End) (h t ε : ℝ) :
    (trial β ρ w A h).tail ε t =
      Sample.failure a (A h) (Sample.resolution h) (state β ρ w h t) t ε := by
  rw [Sample.failure,Sample.event_born]
  unfold trial Experiment.tail result
  simp only [read_launch]
  rfl

/-- Changing the prior within this window changes the asymptotic marginal.
Only the support is used to transport the clock calibration. -/
theorem trial_concentrates (p : Sample.Reads a A (state β ρ w))
    (hm : ∀ᵐ t ∂μ, |t| ≤ a) : Concentrates μ (trial β ρ w A) where
  valid _ hh := trial_valid p hh
  accurate := by
    filter_upwards [hm] with t ht ε he
    simp only [trial_tail]
    exact (p.failure_uniform ε he).tendsto_at (abs_le.mp ht)

def law (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (A : ℝ → End) (h : ℝ) : Measure (ℝ × ℝ) := (trial β ρ w A h).joint (uniform a)

theorem law_prob (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) :
    IsProbabilityMeasure (law β ρ w A h) := by
  letI := uniform_prob w.pos
  exact (trial_valid p hh).joint_probability

theorem law_first (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) :
    (law β ρ w A h).map Prod.fst = uniform a := by
  letI := uniform_prob w.pos
  exact (trial_valid p hh).first

theorem law_born (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h)
    {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    (law β ρ w A h).real B =
      (⟪launch β ρ w h,(flow β ρ w h).observable 0
        (record (flow β ρ w h) (uniform a) (grid a h) (meter A h) B)
        (launch β ρ w h)⟫_ℂ).re := by
  letI := uniform_prob w.pos
  exact joint_born _ (regular_flow _ _ _ _) _ (p.valid h hh) (launch_unit _ _ _ _) hb

theorem law_weak (p : Sample.Reads a A (state β ρ w)) {M : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : Continuous g) (hb : ∀ x, |g x| ≤ M) :
    Tendsto (fun h => ∫ z, g z ∂law β ρ w A h) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, g (t,t) ∂uniform a)) := by
  letI := uniform_prob w.pos
  exact (trial_concentrates p (uniform_window a)).weak hg hb

theorem law_marginal (p : Sample.Reads a A (state β ρ w)) {M : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ M) :
    Tendsto (fun h => ∫ y, f y ∂(law β ρ w A h).map Prod.snd) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, f t ∂uniform a)) := by
  letI := uniform_prob w.pos
  exact (trial_concentrates p (uniform_window a)).marginal hf hb

#print axioms trial_tail
#print axioms trial_concentrates
#print axioms law_prob
#print axioms law_first
#print axioms law_born
#print axioms law_weak
#print axioms law_marginal

end ADM.Quantum.Osgood.Pair.History
