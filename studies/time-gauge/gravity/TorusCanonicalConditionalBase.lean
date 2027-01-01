import TorusCanonicalQuotient

/-! # Reading an additional flag of the same physical outcome -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ENNReal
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
  (keep : (h : ℝ) → Fin (n h) → Prop)

/-- A marginal assumption at each scale, with no conditioning on the displayed reading. -/
def TracksFlag (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : Reading a,
    |ev (clockU (atPlanck β h) ρ w t.val (v h))
        (∑ i ∈ Finset.univ.filter (keep h), E h i) - g t.val| < ε

/-- The complete outcome is retained, even if different outcomes share a display. -/
def outcomeCode (h : ℝ) (i : Fin (n h)) : ℝ := i.val

def outputs (d : (h : ℝ) → Fin (n h) → ℝ) (B : Set ℝ) (h : ℝ) : Finset (Fin (n h)) :=
  Finset.univ.filter (fun i => d h i ∈ B)

/-- Coarse graining of the physical outcome POVM with no selection on true scale. -/
def selected (μ : Measure ℝ) (h : ℝ) (S : Finset (Fin (n h))) : ℝ :=
  (⟪history β ρ w v h,(Pair.History.flow β ρ w h).observable 0
    (∑ i ∈ S, averaged (Pair.History.flow β ρ w h) μ (E h i)) (history β ρ w v h)⟫_ℂ).re

/-- Use only when the denominator is positive, as guaranteed eventually below. -/
def flag_given (μ : Measure ℝ) (B : Set ℝ) (h : ℝ) : ℝ :=
  selected β ρ w v E μ h ((outputs d B h).filter (keep h)) /
    selected β ρ w v E μ h (outputs d B h)

/-- Both numerator and denominator of the conditional probability use the *same*
joint POVM on the quotient. The scale outcome is forgotten by taking `univ`. -/
theorem selected_record (μ : Measure ℝ) (h : ℝ) (S : Finset (Fin (n h))) :
    (∑ i ∈ S, averaged (Pair.History.flow β ρ w h) μ (E h i)) =
      record (Pair.History.flow β ρ w h) μ (outcomeCode (n:=n) h) (E h)
        (univ ×ˢ (outcomeCode (n:=n) h '' (S : Set (Fin (n h))))) := by
  rw [Pair.History.record_output]
  have hinj : Function.Injective (outcomeCode (n:=n) h) := by
    intro i j hmem
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val from hmem)
  have heq : Finset.univ.filter (fun i => outcomeCode (n:=n) h i ∈
      (outcomeCode (n:=n) h '' (S : Set (Fin (n h))))) = S := by
    ext i
    simp [hinj.mem_set_image]
  rw [heq]

theorem selected_joint {μ : Measure ℝ} [IsFiniteMeasure μ] (he : IsPOVM (E h))
    (hv : ‖v h‖ = 1) (S : Finset (Fin (n h))) :
    selected β ρ w v E μ h S =
      ((trial β ρ w v E (outcomeCode (n:=n)) h).joint μ).real
        (univ ×ˢ (outcomeCode (n:=n) h '' (S : Set (Fin (n h))))) := by
  rw [selected,selected_record,born β ρ w v E _ he hv
    (MeasurableSet.univ.prod ((S.finite_toSet.image _).measurableSet))]

theorem selected_display {μ : Measure ℝ} [IsFiniteMeasure μ] (he : IsPOVM (E h))
    (hv : ‖v h‖ = 1) {B : Set ℝ} (hb : MeasurableSet B) :
    selected β ρ w v E μ h (outputs d B h) =
      ((trial β ρ w v E d h).joint μ).real (univ ×ˢ B) := by
  rw [born β ρ w v E d he hv (MeasurableSet.univ.prod hb),Pair.History.record_output]
  rfl

theorem selected_integral {μ : Measure ℝ} [IsFiniteMeasure μ] (he : IsPOVM (E h))
    (hv : ‖v h‖ = 1) (S : Finset (Fin (n h))) :
    selected β ρ w v E μ h S =
      ∫ t, ∑ i ∈ S, ev (clockU (atPlanck β h) ρ w t (v h)) (E h i) ∂μ := by
  rw [selected,observable_inner,← Pair.Sample.ev_eq,map_sum]
  simp_rw [Pair.History.real_averaged _ (regular_flow _ _ _ _), read_history]
  rw [integral_finset_sum]
  intro i _
  have hint := (trial_valid β ρ w v E (outcomeCode (n:=n)) he hv).integrable (μ:=μ) i
  simp only [trial,result,read_history] at hint
  exact hint

#print axioms selected_record
#print axioms selected_joint
#print axioms selected_display
#print axioms selected_integral

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
