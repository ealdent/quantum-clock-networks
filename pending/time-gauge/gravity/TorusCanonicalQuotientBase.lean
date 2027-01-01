import TorusGravitonHistory
import TorusQuadraticNet

/-! # A fixed launch vector and arbitrary finite measurements on the physical history -/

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

/-- The quotient class is fixed by its initial datum alone. -/
def history (h : ℝ) : (Pair.History.flow β ρ w h).Reduced :=
  ((Pair.History.flow β ρ w h).read 0).symm (v h)

theorem norm_history (h : ℝ) : ‖history β ρ w v h‖ = ‖v h‖ :=
  LinearIsometryEquiv.norm_map _ _

theorem read_history (h t : ℝ) :
    (Pair.History.flow β ρ w h).read t (history β ρ w v h) = clockU (atPlanck β h) ρ w t (v h) := by
  rw [← (Pair.History.flow β ρ w h).read_transport 0 t,history,LinearIsometryEquiv.apply_symm_apply]
  change (continuum (atPlanck β h) ρ w).evolve (TorusAtlas.Clip.rate (atPlanck β h) c) (s+0) (s+t) (v h) = _
  rw [add_zero]
  rfl

theorem invariant (h b t : ℝ) :
    (Pair.History.flow β ρ w h).U (t-b) t (clockU (atPlanck β h) ρ w (t-b) (v h)) =
      clockU (atPlanck β h) ρ w t (v h) := by
  rw [← read_history,← read_history,Dynamics.read_invariant]

/-- A query transports any effect, including the whole error event, to the quotient. -/
theorem query_born (h t : ℝ) (B : End) :
    (⟪history β ρ w v h,(Pair.History.flow β ρ w h).observable t B (history β ρ w v h)⟫_ℂ).re =
      ev (clockU (atPlanck β h) ρ w t (v h)) B := by
  rw [observable_inner,read_history]
  rfl

def trial (h : ℝ) : Experiment :=
  result (Pair.History.flow β ρ w h) (d h) (E h) (history β ρ w v h)

def law (h : ℝ) : Measure (ℝ × ℝ) := (trial β ρ w v E d h).joint (Pair.History.uniform a)

def Calibrated : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 0 < q → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : Reading a,
    ev (clockU (atPlanck β h) ρ w t.val (v h))
      (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |t.val - d h i|), E h i) < q

theorem trial_tail (h t ε : ℝ) :
    (trial β ρ w v E d h).tail ε t =
      ev (clockU (atPlanck β h) ρ w t (v h))
        (∑ i ∈ Finset.univ.filter (fun i => ε ≤ |t - d h i|), E h i) := by
  unfold trial Experiment.tail result
  simp only [read_history,map_sum,abs_sub_comm t]

theorem trial_valid (he : IsPOVM (E h)) (hv : ‖v h‖ = 1) :
    (trial β ρ w v E d h).Valid :=
  valid_result _ _ he ((norm_history β ρ w v h).trans hv)

theorem born {μ : Measure ℝ} [IsFiniteMeasure μ] (he : IsPOVM (E h)) (hv : ‖v h‖ = 1)
    {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    ((trial β ρ w v E d h).joint μ).real B =
      (⟪history β ρ w v h,(Pair.History.flow β ρ w h).observable 0
        (record (Pair.History.flow β ρ w h) μ (d h) (E h) B) (history β ρ w v h)⟫_ℂ).re :=
  Pair.History.joint_born _ (regular_flow _ _ _ _) _ he ((norm_history β ρ w v h).trans hv) hb

/-- One averaging test represents the chosen history for all finite outcome sets,
outputs, priors and joint events. It remains a representative under translation. -/
theorem representative (hv : ‖v h‖ = 1) :
    ∃ x : tests ↥neutral, (Pair.History.flow β ρ w h).classOf x = history β ρ w v h ∧
      (∀ b, (Pair.History.flow β ρ w h).classOf ((Pair.History.flow β ρ w h).act b x) = history β ρ w v h) ∧
      (∫ b : ℝ, ⟪x.val,(Pair.History.flow β ρ w h).W b x.val⟫_ℂ) = 1 ∧
      ∀ (m : ℕ) (P : Fin m → End) (out : Fin m → ℝ), IsPOVM P →
      ∀ μ : Measure ℝ, IsProbabilityMeasure μ → ∀ B : Set (ℝ × ℝ), MeasurableSet B →
        ((result (Pair.History.flow β ρ w h) out P (history β ρ w v h)).joint μ).real B =
          (∫ b : ℝ, ⟪x.val,(Pair.History.flow β ρ w h).W b
            ((Pair.History.flow β ρ w h).lifted 0
              (record (Pair.History.flow β ρ w h) μ out P B) x.val)⟫_ℂ).re := by
  obtain ⟨x,hx⟩ := (Pair.History.flow β ρ w h).classOf_surjective (history β ρ w v h)
  refine ⟨x,hx,fun b => ((Pair.History.flow β ρ w h).classOf_act x b).trans hx,?_,?_⟩
  · rw [← Pair.History.group_average,hx,inner_self_eq_norm_sq_to_K,norm_history,hv]
    norm_num
  intro m P out hP μ hμ B hb
  rw [Pair.History.measured,hx]
  exact Pair.History.joint_born _ (regular_flow _ _ _ _) _ hP
    ((norm_history β ρ w v h).trans hv) hb

#print axioms read_history
#print axioms invariant
#print axioms query_born
#print axioms trial_tail
#print axioms born
#print axioms representative

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
