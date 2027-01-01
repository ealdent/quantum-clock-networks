import HorizontalGaugeBilinear
import HorizontalGaugePrincipal

/-! # The bounded tests on actual continuous samples

The smearing laws can be positive smooth bumps on Euclidean lifts
with support shrinking to the desired center. Periodizing such bumps
gives smooth torus smearings. No bounds on the random metric or its
inverse enter the passage to the limit. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded


structure Smoothing where
  law : ℕ → V → Measure V
  mass : ∀ k x, IsProbabilityMeasure (law k x)
  size : ∀ k x, ∀ᵐ y ∂law k x, dist y x ≤ decay k

namespace Smoothing
variable (s : Smoothing)
def mean (k : ℕ) (x : V) (a : Data) := ∫ y, a y ∂s.law k x

theorem bound {a : Data} {M : ℝ} (ha : ∀ y, |a y| ≤ M) (k : ℕ) (x : V) :
    |s.mean k x a| ≤ M := by
  letI := s.mass k x
  have h := norm_integral_le_of_norm_le_const (μ:=s.law k x) (f:=a)
    (C:=M) (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact ha y)
  simpa only [mean,Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using h

theorem tends {a : Data} {M : ℝ} (hc : Continuous a) (ha : ∀ y, |a y| ≤ M) (x : V) :
    Tendsto (fun k => s.mean k x a) atTop (𝓝 (a x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=x)) (ε/2) (by positivity)
  have ht : Tendsto decay atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with k hk
  letI := s.mass k x
  have hi : Integrable a (s.law k x) := Integrable.of_bound hc.aestronglyMeasurable M
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact ha y)
  have hn := norm_integral_le_of_norm_le_const (μ:=s.law k x) (f:=fun y => a y-a x)
    (C:=ε/2) ((s.size k x).mono fun y hy => by
      rw [← dist_eq_norm]; exact (h (hy.trans_lt hk)).le)
  rw [integral_sub hi (integrable_const _),integral_const,measureReal_univ_eq_one,
    mul_one,one_smul] at hn
  rw [dist_eq_norm]
  exact hn.trans_lt (by linarith)

theorem measurable {Ω : Type} [MeasurableSpace Ω] {a : Ω → Data}
    (ha : Measurable (Function.uncurry a)) (k : ℕ) (x : V) :
    Measurable fun z => s.mean k x (a z) := by
  letI := s.mass k x
  exact (ha.stronglyMeasurable.integral_prod_right (ν:=s.law k x)).measurable

end Smoothing
#print axioms Smoothing.tends
#print axioms Smoothing.measurable
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
