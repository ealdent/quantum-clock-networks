import HJSampleCesaro
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Observable events for quadratic mode averages
-/

noncomputable section
open Filter Finset MeasureTheory
open scoped Topology

namespace ADM.Quantum.HJ.Sample

theorem measurable_scale (σ : ℕ → ℝ) : Measurable (scale σ) := by
  unfold scale
  fun_prop

theorem measurable_statistic (N : ℕ) : Measurable fun y => statistic y N := by
  unfold statistic
  exact (Finset.measurable_sum _ fun n _ =>
    ((measurable_pi_apply n).pow_const 2).const_mul _).div_const _

/-- The event is defined on observed coordinates, independently of the unobserved noise. -/
def event (L : ℝ) : Set (ℕ → ℝ) := {y | Tendsto (statistic y) atTop (𝓝 L)}

theorem measurable_event (L : ℝ) : MeasurableSet (event L) :=
  measurableSet_tendsto (𝓝 L) measurable_statistic

theorem event_disjoint {L M : ℝ} (h : L ≠ M) : Disjoint (event L) (event M) :=
  Set.disjoint_left.2 fun _ hy hz => h (tendsto_nhds_unique hy hz)

/-- One Borel estimator, available without advance knowledge of the limiting variance coefficient.
Only its value on sequences with a converging statistic is used. -/
def estimate (y : ℕ → ℝ) : ℝ := limsup (statistic y) atTop

theorem measurable_estimate : Measurable estimate :=
  Measurable.limsup measurable_statistic

theorem estimate_eq {L : ℝ} {y : ℕ → ℝ} (hy : y ∈ event L) : estimate y = L :=
  Tendsto.limsup_eq hy

#print axioms measurable_scale
#print axioms measurable_statistic
#print axioms measurable_event
#print axioms event_disjoint
#print axioms measurable_estimate
#print axioms estimate_eq

end ADM.Quantum.HJ.Sample
