import SliceSampleAnomaly
import Mathlib.Order.Filter.Curry

/-! # Two-scale recovery including the norms of the original data -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Sample
open Pair Shift Hardy
variable {f : Frame} {S : Finset X}
  {Z : ℕ → ℕ → ↥(domain f S Space)} {Φ : ℕ → ↥(domain f S H)}
  {p : Probe f S} {x : H}

/-- The first index resolves the background. The carrier may have to
grow arbitrarily fast as this index grows. -/
def regime : Filter (ℕ × ℕ) := atTop.curry atTop

def Recovers (Z : ℕ → ℕ → ↥(domain f S Space)) (p : Probe f S) (x : H) : Prop :=
  Tendsto (fun ij : ℕ × ℕ => p.read Space (Z ij.1 ij.2) - raise ij.2 x) regime (𝓝 0)

theorem recovers (hb : ∀ i, Approaches (Z i) (Φ i))
    (hm : Tendsto (fun i => p.read H (Φ i)) atTop (𝓝 x)) : Recovers Z p x := by
  rw [Recovers, Metric.tendsto_nhds]
  intro ε hε
  rw [regime,eventually_curry_iff]
  filter_upwards [Metric.tendsto_nhds.mp hm (ε/2) (by linarith)] with i hi
  filter_upwards [Metric.tendsto_nhds.mp (hb i p) (ε/2) (by linarith)] with j hj
  simp only [dist_eq_norm,sub_zero] at hi hj ⊢
  have hk := (raise j).le_of_opNorm_le (raise_norm j) (p.read H (Φ i) - x)
  rw [one_mul,map_sub] at hk
  exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (raise j (p.read H (Φ i))) _) (by linarith)

theorem Recovers.norms (hr : Recovers Z p x) :
    Tendsto (fun ij : ℕ × ℕ => ‖p.read Space (Z ij.1 ij.2)‖) regime (𝓝 ‖x‖) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := Metric.tendsto_nhds.mp hr (ε/2) (by linarith)
  rw [regime,eventually_curry_iff] at h ⊢
  filter_upwards [h] with i hi
  filter_upwards [hi,Metric.tendsto_nhds.mp (lift_norm x) (ε/2) (by linarith)] with j hj hk
  rw [dist_zero_right,raise_apply] at hj
  refine lt_of_le_of_lt (dist_triangle _ ‖lift j x‖ _) ?_
  have ha := dist_norm_norm_le (p.read Space (Z i j)) (lift j x)
  linarith

#print axioms recovers
#print axioms Recovers.norms

end Sample

end ADM.Slice
