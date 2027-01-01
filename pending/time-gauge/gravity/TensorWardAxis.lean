import DensityCovWard

/-!
# Ward identity along a single axis

Each coefficient is an arbitrary smooth function of all three coordinates.
Only the shift amplitude is restricted to one coordinate. No continuity,
positivity or symmetry assumption on the bilinear form is needed.
-/
noncomputable section
namespace ADM.Quantum.TensorWard
open TorusSpace DensityCov
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000

def Axial (i : Fin 3) (h : R) : Prop := ∀ j, j ≠ i → chart.d j h = 0

variable {i : Fin 3} {a b : R}

theorem axial_one (i : Fin 3) : Axial i 1 :=
  fun j _ => Derivation.map_one_eq_zero (chart.d j)

theorem axial_sn (i : Fin 3) : Axial i (sn i) :=
  fun j h => by rw [d_sn,if_neg h]

theorem axial_cs (i : Fin 3) : Axial i (cs i) :=
  fun j h => by rw [d_cs,if_neg h]

theorem Axial.mul (ha : Axial i a) (hb : Axial i b) : Axial i (a*b) := by
  intro j hj
  rw [Derivation.leibniz,hb j hj,ha j hj,smul_zero,smul_zero,zero_add]

theorem Axial.deriv (ha : Axial i a) : Axial i (chart.d i a) := by
  intro j hj
  rw [chart.commute j i,ha j hj,map_zero]

def AxisWard (i : Fin 3) (w : ℝ) (B : Form) : Prop :=
  ∀ h, Axial i h → ∀ f g : R, B (ρ w i h f) g + B f (ρ w i h g) = 0

/-- A difference of anticommutators is pure multiplication. -/
theorem second (w : ℝ) (i : Fin 3) (h k f : R) :
    (ρ w i h (ρ w i k f) + ρ w i k (ρ w i h f)) -
    (ρ w i 1 (ρ w i (h*k) f) + ρ w i (h*k) (ρ w i 1 f)) =
    (2*w*(w-1)) • ((chart.d i h * chart.d i k) * f) := by
  apply eval_ext
  intro x
  simp only [ρ,Derivation.leibniz,Derivation.map_one_eq_zero,Derivation.map_smul,
    map_add,map_mul,map_one,map_zero,map_sub,map_smul,smul_eq_mul]
  ring

variable {w : ℝ} {B : Form}

namespace AxisWard

theorem twice (H : AxisWard i w B) (ha : Axial i a) (hb : Axial i b) (f g : R) :
    B (ρ w i a (ρ w i b f)) g = B f (ρ w i b (ρ w i a g)) := by
  linear_combination H a ha (ρ w i b f) g - H b hb f (ρ w i a g)

/-- Skew symmetry twice reverses products. -/
theorem symmetric (H : AxisWard i w B) (hz : w ≠ 0) (ho : w ≠ 1)
    (ha : Axial i a) (hb : Axial i b) (f g : R) :
    B ((chart.d i a * chart.d i b) * f) g = B f ((chart.d i a * chart.d i b) * g) := by
  apply mul_left_cancel₀ (show 2*w*(w-1) ≠ 0 from
    mul_ne_zero (mul_ne_zero two_ne_zero hz) (sub_ne_zero.mpr ho))
  have e (u v : R) : B ((2*w*(w-1)) • u) v = 2*w*(w-1)*B u v := by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have d (u v : R) : B u ((2*w*(w-1)) • v) = 2*w*(w-1)*B u v := by
    rw [map_smul,smul_eq_mul]
  rw [← e,← d,← second,← second]
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  linear_combination H.twice ha hb f g + H.twice hb ha f g -
    H.twice (axial_one i) (ha.mul hb) f g - H.twice (ha.mul hb) (axial_one i) f g

/-- If multiplication by h is symmetric, skew symmetry of the shift
with that amplitude forces the derivative of h to be null. -/
theorem derivative (H : AxisWard i w B) (hh : w ≠ 1/2) (ha : Axial i a)
    (hs : ∀ f g, B (a*f) g = B f (a*g)) (f g : R) :
    B (chart.d i a * f) g = 0 := by
  have h := H a ha f g
  simp only [ρ,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at h
  have u := H 1 (axial_one i) (a*f) g
  rw [rho_const,rho_const,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    mul_comm f,map_add,LinearMap.add_apply,hs f] at u
  have v := H 1 (axial_one i) f (a*g)
  rw [rho_const,rho_const,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    mul_comm g,map_add,← hs (chart.d i f)] at v
  apply (mul_eq_zero.mp (show (2*w-1)*B (chart.d i a * f) g = 0 by
    linear_combination h + (w-1)*u - w*v)).resolve_left
  intro he
  apply hh
  linarith

private theorem partition (i : Fin 3) :
    (chart.d i (chart.d i (sn i) * chart.d i (sn i))) ^ 2 +
    (chart.d i (chart.d i (sn i) * chart.d i (cs i))) ^ 2 = 1 := by
  apply eval_ext
  intro x
  have he := congrArg (eval x) (circle i)
  rw [map_add,map_pow,map_pow,map_one] at he
  simp only [d_sn,d_cs,ite_true,Derivation.leibniz,smul_eq_mul,map_neg,map_pow,map_mul,
    map_add,map_one]
  linear_combination (eval x (sn i) ^ 2 + eval x (cs i) ^ 2 + 1) * he

theorem zero (H : AxisWard i w B) (hz : w ≠ 0) (hh : w ≠ 1/2) (ho : w ≠ 1)
    (f g : R) : B f g = 0 := by
  let u := chart.d i (chart.d i (sn i) * chart.d i (sn i))
  let v := chart.d i (chart.d i (sn i) * chart.d i (cs i))
  have hu : B (u*(u*f)) g = 0 :=
    H.derivative hh ((axial_sn i).deriv.mul (axial_sn i).deriv)
      (H.symmetric hz ho (axial_sn i) (axial_sn i)) (u*f) g
  have hv : B (v*(v*f)) g = 0 :=
    H.derivative hh ((axial_sn i).deriv.mul (axial_cs i).deriv)
      (H.symmetric hz ho (axial_sn i) (axial_cs i)) (v*f) g
  have e : u*(u*f) + v*(v*f) = f := by
    rw [← mul_assoc,← mul_assoc,← add_mul,← sq,← sq,show u^2+v^2 = 1 from partition i,one_mul]
  have d := congrArg (fun a => B a g) e
  simpa only [map_add,LinearMap.add_apply,hu,hv,zero_add] using d.symm

#print axioms second
#print axioms symmetric
#print axioms derivative
#print axioms zero
end AxisWard
end ADM.Quantum.TensorWard
