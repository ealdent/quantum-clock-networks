import TorusCanonicalQuotientBase
import TorusCanonicalCascade

/-! # Ordered Kraus transitions and their Born weights on the physical quotient -/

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

open Trials (Record)
variable {ι : Type*} {k : ℕ} {A : ι → End}

/-- Apply one ordered record at the sampled scale. The output is an
unnormalized new history, with no division by the probability of a rare branch. -/
def branch (D : Dynamics ↥neutral) (t : ℝ) (A : ι → End) (r : Record ι k) :
    D.Reduced →L[ℂ] D.Reduced :=
  D.observable t (Cascade.W A r)

theorem branch_step (D : Dynamics ↥neutral) (t : ℝ) (A : ι → End)
    (i : ι) (r : Record ι k) (x : D.Reduced) :
    branch D t A (Cascade.prefixEquiv ι k (i,r)) x =
      branch D t A r (D.observable t (A i) x) := by
  apply (D.read t).injective
  unfold branch
  rw [D.read_observable,D.read_observable,D.read_observable,Cascade.W_prefix,
    ContinuousLinearMap.mul_apply]

theorem branch_read (D : Dynamics ↥neutral) (t b : ℝ) (A : ι → End)
    (r : Record ι k) (x : D.Reduced) :
    D.read b (branch D t A r x) = D.U t b (Cascade.W A r (D.read t x)) := by
  rw [← D.read_transport t b,branch,D.read_observable]

theorem branch_class (D : Dynamics ↥neutral) (t b : ℝ) (A : ι → End)
    (r : Record ι k) (x : tests ↥neutral) :
    D.classOf (D.applyTest t (Cascade.W A r) (D.act b x)) =
      branch D t A r (D.classOf x) := by
  rw [← D.observable_descends,D.classOf_act]
  rfl

theorem branch_born (D : Dynamics ↥neutral) (t : ℝ) (A : ι → End)
    (r : Record ι k) (x : D.Reduced) :
    (⟪x,D.observable t (Cascade.effect A r) x⟫_ℂ).re = ‖branch D t A r x‖^2 := by
  rw [observable_inner,← Pair.Sample.ev_eq,Cascade.born,
    ← (D.read t).norm_map (branch D t A r x),branch,D.read_observable]

variable [Fintype ι]

theorem branch_balance (D : Dynamics ↥neutral) (t : ℝ) (hA : ∑ i, star (A i) * A i = 1)
    (k : ℕ) (x : D.Reduced) :
    ∑ r : Record ι k, ‖branch D t A r x‖^2 = ‖x‖^2 := by
  simp_rw [← branch_born,observable_inner,← Pair.Sample.ev_eq]
  rw [← map_sum,Cascade.total hA,Pair.Sample.ev_one,LinearIsometryEquiv.norm_map]

/-- The joint law is the integral of true branch norms on the quotient.
All steps of a given record use the same sampled scale and the same input system. -/
theorem branch_law (D : Dynamics ↥neutral) (hA : ∑ i, star (A i) * A i = 1)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {x : D.Reduced} (hx : ‖x‖ = 1)
    (out : Record ι k → ℝ) {B : Set (ℝ × ℝ)} (hb : MeasurableSet B) :
    ((result D (fun i => out ((Cascade.index ι k).symm i))
      (fun i => Cascade.effect A ((Cascade.index ι k).symm i)) x).joint μ).real B =
      ∫ t, ∑ r : Record ι k, ((fun s => (s,out r)) ⁻¹' B).indicator
        (fun s => ‖branch D s A r x‖^2) t ∂μ := by
  rw [(valid_result D _ (Cascade.povm hA k) hx).joint_real hb]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only [Experiment.likelihood,Experiment.sectionAt,result]
  rw [← (Cascade.index ι k).symm.sum_comp
    (fun r => ((fun s => (s,out r)) ⁻¹' B).indicator (fun s => ‖branch D s A r x‖^2) t)]
  simp only [← branch_born,observable_inner,Pair.Sample.ev_eq]

#print axioms branch_step
#print axioms branch_read
#print axioms branch_class
#print axioms branch_born
#print axioms branch_balance
#print axioms branch_law

end ADM.Quantum.Osgood.Quadratic.Canonical.Quotient
