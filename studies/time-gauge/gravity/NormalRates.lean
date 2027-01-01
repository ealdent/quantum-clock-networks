import NormalTraceTilt
import NormalLabels

/-! # The selected cofactor, trace and potential rates are ADM symbol identities -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

def Sends (a b : L) (c : ℝ) (d : L) : Prop :=
  ∀ z, region.calculus.value z (Γ a b) = (c/2) * region.calculus.value z d

theorem sends_of_rate {a b d : L} {c : ℝ}
    (h : ∀ z, region.velocity z b (step a z) = (c/2) • region.read z d) :
    Sends a b c d := by
  intro z
  rw [gamma_step,h,map_smul,smul_eq_mul]
  rfl

theorem raise_force (f : R) :
    Sends squareDensity (spatialForce (metricCoeff metric.v) f)
      (-1/2) (spatialForce (metricCoeff squareDensity) f) := by
  apply sends_of_rate
  intro z
  rw [show (-1/2:ℝ)/2 = -1/4 by norm_num]
  exact force_change z f (raise_b z) (by rw [confL,conf_scalar])

theorem raise_matter (u : Interaction) (f : R) :
    Sends squareDensity (matter metric.v u f) (-3/2) (matter squareDensity u f) := by
  apply sends_of_rate
  intro z
  rw [show (-3/2:ℝ)/2 = -3/4 by norm_num]
  exact matter_change z u f (raise_v z) (by rw [confL,conf_scalar])

theorem degree_force (f : R) :
    Sends metric.v (spatialForce (metricCoeff squareDensity) f)
      (-1) (spatialForce (metricCoeff squareDensity) f) := by
  apply sends_of_rate
  intro z
  exact force_change z f (degree_b z) (by rw [confV,conf_scalar])

theorem degree_matter (u : Interaction) (f : R) :
    Sends metric.v (matter squareDensity u f) (-3/2) (matter squareDensity u f) := by
  apply sends_of_rate
  intro z
  rw [show (-3/2:ℝ)/2 = -3/4 by norm_num]
  exact matter_change z u f (degree_v z) (by rw [confV,conf_scalar])

theorem erase_metric (f : R) :
    Sends metricTrace (spatialForce (metricCoeff squareDensity) f)
      (-2) (spatialForce (diagCoeff metric.v) f) := by
  apply sends_of_rate
  intro z
  refine force_change z f ?_ (trace_scalar z)
  intro i j
  rw [metricCoeff,trace_cofactor,diagCoeff,map_mul (region.read z),read_v,Region.read_const,
    show (-2:ℝ)/2 = -1 by norm_num,neg_smul,one_smul]

theorem raise_diagonal (f : R) :
    Sends squareDensity (spatialForce (diagCoeff metric.v) f)
      (-3/2) (spatialForce (diagCoeff squareDensity) f) := by
  apply sends_of_rate
  intro z
  rw [show (-3/2:ℝ)/2 = -3/4 by norm_num]
  exact force_change z f (diag_change z (raise_v z)) (by rw [confL,conf_scalar])

theorem lower_diagonal (n : ℕ) :
    Sends metric.w (spatialForce (diagCoeff squareDensity) (mode n))
      (3/2 * (n:ℝ)^2) (fieldTest (mode n)) := by
  have e : Sends metric.w (spatialForce (diagCoeff squareDensity) (mode n))
      (3/2) (spatialForce (diagCoeff 1) (mode n)) := by
    apply sends_of_rate
    intro z
    rw [show (3/2:ℝ)/2 = 3/4 by norm_num]
    exact force_change z _ (diag_change z (by rw [lower_v,map_one])) (by rw [confW,conf_scalar])
  intro z
  rw [e z,flat_force]
  ring

#print axioms sends_of_rate
#print axioms raise_force
#print axioms raise_matter
#print axioms degree_force
#print axioms degree_matter
#print axioms erase_metric
#print axioms raise_diagonal
#print axioms lower_diagonal
end ADM.Quantum.NormalField
