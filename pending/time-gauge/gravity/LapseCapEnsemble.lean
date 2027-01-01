import LapsePhaseProbes
import LapseCapSymbol

/-! # Metric samples and exact identifications of the ADM insertions -/
noncomputable section
namespace ADM.LapseShell.Cap
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace Torus Budget Quantum
open scoped Real
set_option maxRecDepth 3400
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {out : R → R → Torus.State μ F} {κ : ℝ}
open Wheeler Phase
variable {l m : R} (P : Patch l m)

/-- The sample space can carry other fields and multiplicity. Joint
measurability is imposed only on the scalar volume density here. -/
structure Ensemble (Ω : Type) [MeasurableSpace Ω] where
  metricAt : Ω → Q
  meas : Measurable (fun y : Ω × Cell => sample (g (metricAt y.1)).v y.2)

variable (d : Ensemble Ω)

def Ensemble.volume : Density Ω where
  v z := sample (g (d.metricAt z)).v
  measurable := d.meas
  nn z := Eventually.of_forall fun y => (g_positive (d.metricAt z) (loc y)).le

def Ensemble.A (z : Ω) := (posTest d.volume z).A

theorem Ensemble.value (z : Ω) (p : R) :
    d.A z p = region.calculus.value (d.metricAt z) (insertion p) := by
  rw [Cap.value,← sample_avg]
  change (∫ x, sample p x * a (sample (g (d.metricAt z)).v x) ∂ν) = _
  simp only [sample,map_mul,α_eval]

theorem Ensemble.cs (z : Ω) (p : R) : (d.A z p)^2 ≤ (1:ℝ)^2 * avg (p*p) :=
  (posTest d.volume z).cs p

def γ (z : Q) := (g z).v * α z ^ 4

theorem γ_positive (z : Q) (x : Point) : 0 < eval x (γ z) := by
  rw [γ,map_mul,map_pow,α_eval]
  exact mul_pos (g_positive _ _) (pow_pos (a_pos (g_positive _ _).le) _)

theorem Ensemble.exact (z : Ω) (p : R) :
    smear (charge d.volume z) p = avg (p * γ (d.metricAt z)) := by
  rw [← sample_avg]
  change (∫ x, sample p x * c (sample (g (d.metricAt z)).v x) ∂ν) = _
  simp only [sample,γ,map_mul,map_pow,α_eval,c]

theorem Ensemble.contact (z : Ω) (N p q : R) :
    -2 * avg (Symbol.contract (covector (d.metricAt z) p)
      (Symbol.A (g (d.metricAt z)) N (covector (d.metricAt z) q))) =
      (3/4:ℝ) * smear (charge d.volume z) (N*p*q) := by
  rw [kinetic,d.exact]
  rfl

def Ensemble.D (l m : R) (z : Ω) := Smooth.density (region.read (d.metricAt z) (current l m))

theorem Ensemble.response (l m : R) (z : Ω) (p : R) :
    d.D l m z p = region.calculus.value (d.metricAt z) ((deform l m).S (insertion p)) :=
  (deformation _ _ _ _).symm
#print axioms Ensemble.value
#print axioms Ensemble.cs
#print axioms γ_positive
#print axioms Ensemble.exact
#print axioms Ensemble.contact
#print axioms Ensemble.response

end ADM.LapseShell.Cap
