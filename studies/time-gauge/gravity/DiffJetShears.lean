import DiffJetLifts

/-! # Two triangular smooth shears with exact inverses on the three-torus -/
noncomputable section
namespace ADM.DiffJet
open Finset Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 220000

namespace Three
open TorusSpace

namespace Sharp

def first (a : ℝ) : Field := fun i => if i = 1 then a • sn 0 ^ 4 else 0
def second (b : ℝ) : Field := fun i => if i = 2 then b • (sn 0 ^ 4 * sn 1) else 0

theorem lift_first (a : ℝ) (x : Point) (i : Fin 3) :
    lift (first a) x i = x i + if i = 1 then a * Real.sin (x 0) ^ 4 else 0 := by
  change x i + eval x (first a i) = _
  by_cases h : i = 1 <;> simp [first,h]

theorem lift_second (b : ℝ) (x : Point) (i : Fin 3) :
    lift (second b) x i = x i + if i = 2 then b * (Real.sin (x 0) ^ 4 * Real.sin (x 1)) else 0 := by
  change x i + eval x (second b i) = _
  by_cases h : i = 2 <;> simp [second,h]

theorem first_zero (a : ℝ) : lift (first a) 0 = 0 := by
  funext i
  simp [lift_first]

theorem second_zero (b : ℝ) : lift (second b) 0 = 0 := by
  funext i
  simp [lift_second]

theorem first_inverse (a : ℝ) : Inverse (first a) (first (-a)) := by
  constructor <;> funext x i <;> by_cases he : i = 1 <;>
    simp [Function.comp_apply,lift_first,he,add_assoc]

theorem second_inverse (b : ℝ) : Inverse (second b) (second (-b)) := by
  constructor <;> funext x i <;> by_cases he : i = 2 <;>
    simp [Function.comp_apply,lift_second,he,add_assoc]

theorem compose_zero (a b : ℝ) : lift (compose (second b) (first a)) 0 = 0 := by
  rw [lift_compose,Function.comp_apply,first_zero,second_zero]

theorem forward_last (a b : ℝ) (x : Point) :
    lift (compose (second b) (first a)) x 2 =
    x 2 + b * (Real.sin (x 0)^4 * Real.sin (x 1 + a * Real.sin (x 0)^4)) := by
  simp [lift_compose,lift_second,lift_first]

theorem reverse_last (a b : ℝ) (x : Point) :
    lift (compose (first (-a)) (second (-b))) x 2 =
    x 2 + (-b) * (Real.sin (x 0)^4 * Real.sin (x 1)) := by
  simp [lift_compose,lift_second,lift_first]

theorem mean_first (a : ℝ) : mean (first a) 2 = 0 := by simp [mean,first]

/-- The last component of the mean is a derivative in the second variable. -/
theorem mean_second_first (a b : ℝ) : mean (compose (second b) (first a)) 2 = 0 := by
  let c : Field := fun i => if i = 2 then (-b) • (sn 0 ^ 4 * cs 1) else 0
  let p := compose c (first a) 2
  have hp (x : Point) : eval x p =
      -b * (Real.sin (x 0)^4 * Real.cos (x 1 + a * Real.sin (x 0)^4)) := by
    change eval x (first a 2) + eval (lift (first a) x) (c 2) = _
    simp [c,lift_first,first]
  have hd : chart.d 1 p = compose (second b) (first a) 2 := by
    apply eval_ext
    intro x
    have e := hasDerivAt_axis 1 p x 0
    simp only [zero_smul,add_zero,hp,Pi.add_apply,Pi.smul_apply,TorusSpace.axis,
      smul_eq_mul,one_ne_zero,if_false,mul_zero,if_true,mul_one] at e
    have h := ((hasDerivAt_const (0:ℝ) (x 1)).fun_add (hasDerivAt_id (0:ℝ))).add_const
      (a * Real.sin (x 0) ^ 4)
    have h' := ((h.cos.const_mul (Real.sin (x 0)^4)).const_mul (-b))
    have result := e.unique h'
    change _ = eval x (first a 2) + eval (lift (first a) x) (second b 2)
    simp only [id_eq,add_zero,zero_add,mul_one] at result
    rw [result]
    simp [lift_first,first,second]
  rw [mean,← hd,stokes]

#print axioms first_inverse
#print axioms second_inverse
#print axioms mean_second_first
end Sharp
end Three
end ADM.DiffJet
