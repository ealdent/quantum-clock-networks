import NormalTilt

/-! # Conformal variation of the inverse volume and the two gradient weights -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable (z : Q) (f : R)

theorem velocity_step (a : L) (f : R)
    (h : step a z = conf z f) :
    region.velocity z metric.v (step a z) = (3/2:ℝ) • (f*(g z).v) ∧
    region.velocity z scalar (step a z) = 0 := by
  rw [h]
  exact ⟨conf_v z f,conf_scalar z f⟩

theorem confV : step metric.v z = conf z ((-1/4:ℝ) • (1:R)) := stepV z
theorem confL : step squareDensity z = conf z ((-1/4:ℝ) • (2*(g z).v)) := stepL z
theorem confW : step metric.w z = conf z ((-1/4:ℝ) • (-((g z).w)^2)) := stepW z

theorem raise_v : region.velocity z metric.v (step squareDensity z) =
    (-3/4:ℝ) • region.read z squareDensity := by
  rw [confL,conf_v,squareDensity,map_mul (region.read z),read_v]
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_mul,map_ofNat]
  ring

theorem raise_w : region.velocity z metric.w (step squareDensity z) =
    (3/4:ℝ) • (1:R) := by
  rw [confL,conf_w]
  apply eval_ext
  intro x
  have h := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at h
  simp only [map_smul,smul_eq_mul,map_mul,map_one,map_ofNat]
  linear_combination (3/4)*h

theorem raise_b (i j : I) :
    region.velocity z (metric.v * metric.b i j) (step squareDensity z) =
      (-1/4:ℝ) • region.read z (squareDensity * metric.b i j) := by
  rw [Region.velocity_mul,raise_v,confL,conf_b,read_b,read_v,squareDensity,
    map_mul (region.read z),read_v,map_mul (region.read z),map_mul (region.read z),
    read_v,read_b]
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_mul,map_add,map_ofNat,map_neg]
  ring

theorem lower_v : region.velocity z squareDensity (step metric.w z) =
    (3/4:ℝ) • (1:R) := by
  rw [squareDensity,Region.velocity_mul,confW,conf_v,read_v]
  apply eval_ext
  intro x
  have h := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at h
  simp only [map_smul,smul_eq_mul,map_mul,map_add,map_one,map_neg,map_pow]
  linear_combination (3/4)*(eval x (g z).v * eval x (g z).w + 1)*h

theorem degree_v : region.velocity z squareDensity (step metric.v z) =
    (-3/4:ℝ) • region.read z squareDensity := by
  rw [squareDensity,Region.velocity_mul,confV,conf_v,read_v,map_mul (region.read z),read_v]
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_mul,map_add,map_one]
  ring

theorem degree_b (i j : I) :
    region.velocity z (squareDensity * metric.b i j) (step metric.v z) =
      (-1/2:ℝ) • region.read z (squareDensity * metric.b i j) := by
  rw [Region.velocity_mul,degree_v,confV,conf_b,read_b,map_mul (region.read z),read_b]
  apply eval_ext
  intro x
  simp only [map_smul,smul_eq_mul,map_mul,map_add,map_one,map_neg]
  ring

#print axioms velocity_step
#print axioms confV
#print axioms confL
#print axioms confW
#print axioms raise_v
#print axioms raise_w
#print axioms raise_b
#print axioms lower_v
#print axioms degree_v
#print axioms degree_b
end ADM.Quantum.NormalField
