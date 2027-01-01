import GowdyVolumeUVBase
import GowdyWeylAction
import ConeSolution

/-! # Absolutely convergent evolution in the rotating frame

The first coordinate is u and the second is exp(i w exp t) v.
The resulting off-diagonal coefficients have modulus one half at
every real frequency. The iterated integrals converge uniformly
for bounded elapsed log area, in both directions of time.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set MeasureTheory
open Weyl (phase)
open Complex (I)
open scoped Topology Interval ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

namespace Series

def start (j : Bool) : ℂ := if j then 1 else 0

def link (j : Bool) (w t : ℝ) : ℂ :=
  phase (if j then -(w * Real.exp t) else w * Real.exp t) / 2

def term : ℕ → Bool → ℝ → ℝ → ℝ → ℂ
  | 0, j, _, _, _ => start j
  | n+1, j, w, a, b => ∫ t in a..b, link j w t * term n (!j) w a t

def value (j : Bool) (w a b : ℝ) : ℂ := ∑' n, term n j w a b

theorem link_norm (j : Bool) (w t : ℝ) : ‖link j w t‖ = 1/2 := by
  rw [link,norm_div,Weyl.phase_norm]
  norm_num

theorem link_joint (j : Bool) : Continuous (fun z : ℝ × ℝ => link j z.1 z.2) := by
  cases j <;> simp only [link,Bool.false_eq_true,if_false,if_true] <;>
    exact (Weyl.phase_cont.comp (by fun_prop)).div_const _

theorem term_joint (n : ℕ) (j : Bool) :
    Continuous (fun z : ℝ × ℝ × ℝ => term n j z.1 z.2.1 z.2.2) := by
  induction n generalizing j with
  | zero => exact continuous_const
  | succ n ih =>
    refine Cone.interval_cont
      (F:=fun z : (ℝ × ℝ × ℝ) × ℝ =>
        link j z.1.1 z.2 * term n (!j) z.1.1 z.1.2.1 z.2)
      ?_ (by fun_prop) (by fun_prop)
    have h₁ : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.1,z.2)) := by fun_prop
    have h₂ : Continuous (fun z : (ℝ × ℝ × ℝ) × ℝ => (z.1.1,z.1.2.1,z.2)) := by fun_prop
    exact ((link_joint j).comp h₁).mul ((ih (!j)).comp h₂)

theorem term_bound (n : ℕ) (j : Bool) (w a b : ℝ) :
    ‖term n j w a b‖ ≤ (|b-a|/2)^n / n.factorial := by
  induction n generalizing j b with
  | zero => cases j <;> simp [term,start]
  | succ n ih =>
    rw [term]
    refine (Cone.integrate_power (C:= (1/2) * ((1/2)^n / n.factorial)) n ?_).trans ?_
    · intro t _
      rw [norm_mul,link_norm]
      refine (mul_le_mul_of_nonneg_left (ih (!j) t) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
      exact le_of_eq (by ring)

theorem summable (j : Bool) (w a b : ℝ) : Summable (fun n => term n j w a b) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial (|b-a|/2))
    (fun n => term_bound n j w a b)

theorem bound (j : Bool) (w a b : ℝ) :
    ‖value j w a b‖ ≤ Real.exp (|b-a|/2) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (norm_tsum_le_tsum_norm (summable j w a b).norm).trans
    ((summable j w a b).norm.tsum_le_tsum (fun n => term_bound n j w a b)
      (Real.summable_pow_div_factorial _))

theorem joint (j : Bool) :
    Continuous (fun z : ℝ × ℝ × ℝ => value j z.1 z.2.1 z.2.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := |z.2.2-z.2.1|/2 + 1
  let B := {p : ℝ × ℝ × ℝ | |p.2.2-p.2.1|/2 < R}
  have hb : B ∈ 𝓝 z :=
    (isOpen_lt (by fun_prop : Continuous (fun p : ℝ × ℝ × ℝ => |p.2.2-p.2.1|/2))
      continuous_const).mem_nhds (show |z.2.2-z.2.1|/2 < R from lt_add_one _)
  have hc : ContinuousOn (fun p : ℝ × ℝ × ℝ => value j p.1 p.2.1 p.2.2) B := by
    refine continuousOn_tsum (f:=fun n (p : ℝ × ℝ × ℝ) => term n j p.1 p.2.1 p.2.2)
      (fun n => (term_joint n j).continuousOn) (Real.summable_pow_div_factorial R) ?_
    intro n p hp
    exact (term_bound n j p.1 p.2.1 p.2.2).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (le_of_lt hp) _) (by positivity))
  exact hc.continuousAt hb

theorem fixed (j : Bool) (w a b : ℝ) :
    value j w a b = start j + ∫ t in a..b, link j w t * value (!j) w a t := by
  have h := Cone.interval_sum (a:=a) (b:=b)
    (F:=fun n t => link j w t * term n (!j) w a t)
    (f:=fun t => link j w t * value (!j) w a t)
    (fun n => ((link_joint j).comp (by fun_prop : Continuous (fun t : ℝ => (w,t)))).mul
      ((term_joint n (!j)).comp
        (by fun_prop : Continuous (fun t : ℝ => (w,a,t)))))
    ((Real.summable_pow_div_factorial (|b-a|/2)).mul_left (1/2))
    (fun n t ht => by
      rw [norm_mul,link_norm]
      refine mul_le_mul_of_nonneg_left ((term_bound n (!j) w a t).trans ?_) (by norm_num)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (abs_sub_left_of_mem_uIcc ht) (by norm_num)) n)
          (by positivity))
    (fun t _ => (summable (!j) w a t).hasSum.mul_left _)
  rw [value,(summable j w a b).tsum_eq_zero_add,← h.tsum_eq]
  rfl

theorem initial (j : Bool) (w a : ℝ) : value j w a a = start j := by
  rw [fixed,intervalIntegral.integral_same,add_zero]

theorem derivative (j : Bool) (w a b : ℝ) :
    HasDerivAt (value j w a) (link j w b * value (!j) w a b) b := by
  have h : Continuous (fun t => link j w t * value (!j) w a t) :=
    ((link_joint j).comp (by fun_prop : Continuous (fun t : ℝ => (w,t)))).mul
      ((joint (!j)).comp (by fun_prop : Continuous (fun t : ℝ => (w,a,t))))
  have hd := (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable a b)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).const_add (start j)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (fixed j w a))

#print axioms start
#print axioms link
#print axioms term
#print axioms value
#print axioms link_norm
#print axioms link_joint
#print axioms term_joint
#print axioms term_bound
#print axioms summable
#print axioms bound
#print axioms joint
#print axioms fixed
#print axioms initial
#print axioms derivative
end Series
end ADM.Gowdy.VolumeUV
