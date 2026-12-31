import TorusCanonicalQuotientBounds
import TorusCanonicalQuotientBranch

/-! # Arbitrary calibrated finite readouts on one group-averaged history -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
open ADM.Gowdy.History (Dynamics Kin tests)
open AntiWick.Infinite (End neutral)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Pair.Sample (IsPOVM ev)
open Pair.History (Experiment result valid_result record regular_flow uniform_prob
  uniform_window Concentrates BinLaw miss averaged observable_inner)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c a h ε : ℝ} {u : Atlas s c} (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
  (w : Window u a) {n : ℝ → ℕ}

variable (v : ℝ → ↥neutral) (E : (h : ℝ) → Fin (n h) → End)
  (d : (h : ℝ) → Fin (n h) → ℝ)

/-- The exact joint law is a mixture of *one-copy* outcome kernels. The same
formula covers a single instrument record, including a many-step record. -/
theorem sampled {μ : Measure ℝ} [IsFiniteMeasure μ] (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    ((trial β ρ w v E d h).joint μ).real B =
      ∫ t, ∑ i, ((fun r => (r,d h i)) ⁻¹' B).indicator
        (fun r => ev (clockU (atPlanck β h) ρ w r (v h)) (E h i)) t ∂μ := by
  rw [(trial_valid β ρ w v E d he hv).joint_real hb]
  unfold Experiment.likelihood Experiment.sectionAt trial result
  simp only [read_history]

/-- The scale coordinate is sampled uniformly on the log-scale calibration
window. Its law is separate from the translation-group average. -/
structure Relational : Prop where
  unit : ∀ h > 0, ‖history β ρ w v h‖ = 1
  read : ∀ h t : ℝ, (Pair.History.flow β ρ w h).read t (history β ρ w v h) =
    clockU (atPlanck β h) ρ w t (v h)
  invariant : ∀ h b t : ℝ, (Pair.History.flow β ρ w h).U (t-b) t
    (clockU (atPlanck β h) ρ w (t-b) (v h)) = clockU (atPlanck β h) ρ w t (v h)
  query : ∀ h > 0, ∀ t, Pair.History.Physical (Pair.History.flow β ρ w h) t (E h)
  clock : ∀ h > 0, Pair.History.Physical (Pair.History.flow β ρ w h) 0 (fun i =>
    averaged (Pair.History.flow β ρ w h) (Pair.History.uniform a) (E h i))
  joint : ∀ h > 0, Pair.History.JointPOVM (Pair.History.flow β ρ w h)
    (Pair.History.uniform a) (d h) (E h)
  probability : ∀ h > 0, IsProbabilityMeasure (law β ρ w v E d h)
  born : ∀ h > 0, ∀ B : Set (ℝ × ℝ), MeasurableSet B →
    (law β ρ w v E d h).real B = (⟪history β ρ w v h,(Pair.History.flow β ρ w h).observable 0
      (record (Pair.History.flow β ρ w h) (Pair.History.uniform a) (d h) (E h) B)
      (history β ρ w v h)⟫_ℂ).re
  group : ∀ h > 0, ∃ x : tests ↥neutral,
    (∀ b, (Pair.History.flow β ρ w h).classOf ((Pair.History.flow β ρ w h).act b x) =
      history β ρ w v h) ∧
    (∫ b : ℝ, ⟪x.val,(Pair.History.flow β ρ w h).W b x.val⟫_ℂ) = 1 ∧
    ∀ B : Set (ℝ × ℝ), MeasurableSet B →
      (law β ρ w v E d h).real B =
        (∫ b : ℝ, ⟪x.val,(Pair.History.flow β ρ w h).W b
          ((Pair.History.flow β ρ w h).lifted 0
            (record (Pair.History.flow β ρ w h) (Pair.History.uniform a) (d h) (E h) B)
            x.val)⟫_ℂ).re
  prior : ∀ h > 0, (law β ρ w v E d h).map Prod.fst = Pair.History.uniform a
  accurate : ∀ ε > 0, Tendsto (fun h => (law β ρ w v E d h).real (miss ε))
    (𝓝[>] (0:ℝ)) (𝓝 0)
  diagonal : ∀ (g : ℝ × ℝ → ℝ) (M : ℝ), Continuous g → (∀ x, |g x| ≤ M) →
    Tendsto (fun h => ∫ z, g z ∂law β ρ w v E d h) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, g (t,t) ∂Pair.History.uniform a))
  marginal : ∀ (f : ℝ → ℝ) (M : ℝ), Continuous f → (∀ x, |f x| ≤ M) →
    Tendsto (fun h => ∫ y, f y ∂(law β ρ w v E d h).map Prod.snd) (𝓝[>] (0:ℝ))
      (𝓝 (∫ t, f t ∂Pair.History.uniform a))
  bins : ∀ l r : ℝ, -a ≤ l → r ≤ a → l < r → BinLaw a l r (law β ρ w v E d)

variable {v E d}

/-- No matching, expansion sign, or vacuum hypothesis enters the descent.
The calibration assumption uses the actual physical propagator. -/
theorem relational (he : ∀ h > 0, IsPOVM (E h)) (hv : ∀ h > 0, ‖v h‖ = 1)
    (hc : Calibrated β ρ w v E d) : Relational β ρ w v E d := by
  letI := uniform_prob w.pos
  have f := concentrates β ρ w he hv hc (uniform_window a)
  refine {
    unit := fun h hh => (norm_history β ρ w v h).trans (hv h hh)
    read := read_history β ρ w v
    invariant := invariant β ρ w v
    query := fun h hh t => Pair.History.physical _ t (he h hh)
    clock := fun h hh => Pair.History.averaged_physical _ (regular_flow _ _ _ _) (he h hh)
    joint := fun h hh => Pair.History.joint_povm _ (regular_flow _ _ _ _) _ (he h hh)
    probability := fun h hh => (f.valid h hh).joint_probability
    born := fun h hh _ hb => born β ρ w v E d (he h hh) (hv h hh) hb
    group := ?_
    prior := fun h hh => (f.valid h hh).first
    accurate := fun _ hε => law_miss β ρ w he hv hc hε
    diagonal := fun _ _ hg hb => f.weak hg hb
    marginal := fun _ _ hg hb => f.marginal hg hb
    bins := fun _ _ hl hr hlr => law_bin β ρ w he hv hc hl hr hlr }
  intro h hh
  obtain ⟨x,_,hx,hx',hall⟩ := representative β ρ w v (hv h hh)
  exact ⟨x,hx,hx',hall _ (E h) (d h) (he h hh) _ (uniform_prob w.pos)⟩

#print axioms sampled
#print axioms relational

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
