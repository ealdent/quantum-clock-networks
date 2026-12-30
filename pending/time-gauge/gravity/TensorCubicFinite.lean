import TensorCubicDecay
import EinsteinCollinear

/-! # Transport and integrate the finite Einstein interaction on the physical vacuum -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

variable (e : Catalog) (u : ℝ)

def cutVector (e : Catalog) (c r : ℝ) (K : Finset Site) : fixed e :=
  ⟨Collinear.response e c r 1 K,Collinear.response_mem e c r 1 K⟩

def integrand (e : Catalog) (c u : ℝ) (f : ℝ → ℂ) (K : Finset Site) (r : ℝ) :=
  (f r * (Complex.I * size c r)) • evolution e c r u (cutVector e c r K)

def part (e : Catalog) (c u : ℝ) (f : ℝ → ℂ) (g : Ordered e) (r : ℝ) :=
  (f r * sourceRate g.val e c r) • (g.val.excited e c u - g.val.opposite e c u)

theorem scalar_rate (e : Catalog) (c r : ℝ) (g : Triad) :
    sourceRate g e c r = Complex.I * size c r * ((V g : ℂ) * g.amplitude₃ c r) := by
  rw [sourceRate,forcing_eq,inner_smul_right,← Triad.source_overlap]
  rfl

theorem integrand_eq (c : ℝ) (f : ℝ → ℂ) (K : Finset Site) (r : ℝ) :
    integrand e c u f K r = ∑ g ∈ Collinear.cutoff e K, part e c u f g r := by
  have he : cutVector e c r K =
      ∑ g ∈ Collinear.cutoff e K, Burst.term e c r (Collinear.transition e c r 1) g :=
    Subtype.ext (Collinear.response_eq _ _ _ _ _)
  rw [integrand,he,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [Burst.term,map_smul,map_sub,Triad.evolves,Burst.opposite_evolves,
    Collinear.transition,Pi.one_apply,one_mul,smul_smul,part,scalar_rate,mul_assoc]

theorem part_continuous (h : Continuous f) (hc : c ≠ 0) (g : Ordered e) :
    Continuous (part e c u f g) :=
  (h.mul (rate_continuous e g.val hc)).smul continuous_const

def finite (e : Catalog) (s t c u : ℝ) (f : ℝ → ℂ) (K : Finset Site) :=
  ∫ r in s..t, integrand e c u f K r

theorem continuous_sum (h : Continuous f) (hc : c ≠ 0) (K : Finset Site) :
    finite e s t c u f K =
      ∑ g ∈ Collinear.cutoff e K, Burst.term e c u (data e s t c f) g := by
  unfold finite
  simp_rw [integrand_eq]
  rw [intervalIntegral.integral_finset_sum (fun g _ =>
    (part_continuous e u h hc g).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro g _
  unfold part
  rw [intervalIntegral.integral_smul_const,continuous_source h hc]
  rfl

theorem finite_sum (h : Bump s t f) (hc : c ≠ 0) (K : Finset Site) :
    finite e s t c u f K =
      ∑ g ∈ Collinear.cutoff e K, Burst.term e c u (data e s t c f) g :=
  continuous_sum e u h.regular.continuous hc K

#print axioms integrand_eq
#print axioms finite_sum

end Window

end ADM.Quantum.HJ.TensorCubic
