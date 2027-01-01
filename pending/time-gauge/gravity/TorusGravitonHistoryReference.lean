import TorusGravitonHistoryInterval
import TorusGravitonHistoryPOVM

/-! # The auxiliary evaluation slice used for the representation drops out -/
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

variable {n : ℕ} {E : Fin n → End} {K : End} {A : ℝ → End}
  {μ : Measure ℝ} {V : Set ℝ}
variable (D : Dynamics Hilbert)


/-- Re-express an operator originally written in the zero fibre. -/
def place (r : ℝ) (K : End) : End :=
  (D.U 0 r).toLinearIsometry.toContinuousLinearMap.comp
    (K.comp (D.U r 0).toLinearIsometry.toContinuousLinearMap)

theorem place_apply (r : ℝ) (K : End) (x : Hilbert) :
    place D r K x = D.U 0 r (K (D.U r 0 x)) := rfl

theorem place_lift (r : ℝ) (K : End) :
    D.lifted r (place D r K) = D.lifted 0 K := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [D.lifted_ae r (place D r K) x,D.lifted_ae 0 K x] with t hr h0
  rw [hr,h0,place_apply,D.comp,D.comp]

theorem place_observable (r : ℝ) (K : End) :
    D.observable r (place D r K) = D.observable 0 K := by
  apply ContinuousLinearMap.ext
  intro z
  apply (D.read r).injective
  rw [D.read_observable,place_apply,D.read_transport,
    ← D.read_transport 0 r (D.observable 0 K z),D.read_observable]

theorem law_povm (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) :
    JointPOVM (flow β ρ w h) (uniform a) (grid a h) (meter A h) := by
  letI := uniform_prob w.pos
  exact joint_povm _ (regular_flow _ _ _ _) _ (p.valid h hh)

theorem clock_povm (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) :
    Physical (flow β ρ w h) 0 (fun i =>
      averaged (flow β ρ w h) (uniform a) (meter A h i)) := by
  letI := uniform_prob w.pos
  exact averaged_physical _ (regular_flow _ _ _ _) (p.valid h hh)

/-- The same normalized group-averaged test gives probabilities of *all*
joint events. The inner integral runs over the full gauge group. -/
theorem law_group (p : Sample.Reads a A (state β ρ w)) (hh : 0 < h) :
    ∃ x : tests Hilbert, (flow β ρ w h).classOf x = launch β ρ w h ∧
      (∫ d : ℝ, ⟪x.val,(flow β ρ w h).W d x.val⟫_ℂ) = 1 ∧
      ∀ B : Set (ℝ × ℝ), MeasurableSet B →
        (law β ρ w A h).real B =
          (∫ d : ℝ, ⟪x.val,(flow β ρ w h).W d
            ((flow β ρ w h).lifted 0
              (record (flow β ρ w h) (uniform a) (grid a h) (meter A h) B) x.val)⟫_ℂ).re := by
  obtain ⟨x,hx⟩ := (flow β ρ w h).classOf_surjective (launch β ρ w h)
  refine ⟨x,hx,?_,?_⟩
  · rw [← group_average,hx,inner_self_eq_norm_sq_to_K,launch_unit]
    norm_num
  intro B hb
  rw [measured,hx,law_born p hh hb]

/-- The clock-only effect indexed by i has the sampled mean of the original
time-labelled probabilities as its physical Born weight. -/
theorem clock_born (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (A : ℝ → End) (h : ℝ) (i : Fin (Sample.resolution h+1)) :
    (⟪launch β ρ w h,(flow β ρ w h).observable 0
        (averaged (flow β ρ w h) (uniform a) (meter A h i)) (launch β ρ w h)⟫_ℂ).re =
      ∫ t, Sample.prob (A h) (Sample.resolution h) (state β ρ w h t) i ∂uniform a := by
  letI := uniform_prob w.pos
  rw [observable_inner]
  change Sample.ev _ (averaged _ _ _) = _
  rw [real_averaged _ (regular_flow _ _ _ _)]
  simp only [read_launch]
  rfl

#print axioms place_lift
#print axioms place_observable
#print axioms law_povm
#print axioms law_group
#print axioms clock_povm
#print axioms clock_born

end ADM.Quantum.Osgood.Pair.History
