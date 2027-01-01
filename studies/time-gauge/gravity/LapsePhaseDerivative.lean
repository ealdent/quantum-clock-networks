import LapsePhaseSpin

/-! # Exact harmonic derivatives without a global angle coordinate -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

variable (t : Turn) (i : Fin 3)

def speed := t.x * chart.d i t.y - t.y * chart.d i t.x

theorem tangent :
    t.x * chart.d i t.x + t.y * chart.d i t.y = 0 := by
  have h := congrArg (chart.d i) t.unit
  simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at h
  apply eval_ext
  intro z
  have hh := congrArg (eval z) h
  simp only [map_add,map_mul,map_zero] at hh ⊢
  linarith

theorem derivative :
    chart.d i t.x = -(speed t i * t.y) ∧ chart.d i t.y = speed t i * t.x := by
  constructor
  · calc
      _ = chart.d i t.x * (t.x*t.x+t.y*t.y) - t.x *
          (t.x * chart.d i t.x + t.y * chart.d i t.y) := by
        rw [t.unit,tangent,mul_zero,sub_zero,mul_one]
      _ = _ := by unfold speed; ring
  · calc
      _ = chart.d i t.y * (t.x*t.x+t.y*t.y) - t.y *
          (t.x * chart.d i t.x + t.y * chart.d i t.y) := by
        rw [t.unit,tangent,mul_zero,sub_zero,mul_one]
      _ = _ := by unfold speed; ring

theorem harmonic (n : ℕ) :
    chart.d i (co t n) = -(n * speed t i * si t n) ∧
    chart.d i (si t n) = n * speed t i * co t n := by
  induction n with
  | zero =>
    change chart.d i 1 = -((0:ℕ) * speed t i * 0) ∧
      chart.d i 0 = (0:ℕ) * speed t i * 1
    simp [Derivation.map_one_eq_zero]
  | succ n ih =>
    rw [co_step,si_step]
    simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,ih.1,ih.2,
      (derivative t i).1,(derivative t i).2,Nat.cast_succ]
    constructor <;> ring

def cosDiff (n m : ℕ) := co t n * co t m + si t n * si t m
def sinDiff (n m : ℕ) := si t n * co t m - co t n * si t m

theorem diff_pair (n m : ℕ) :
    chart.d i (cosDiff t n m) = -(((n:R)-m) * speed t i * sinDiff t n m) ∧
    chart.d i (sinDiff t n m) = ((n:R)-m) * speed t i * cosDiff t n m := by
  simp only [cosDiff,sinDiff,map_add,map_sub,Derivation.leibniz,smul_eq_mul,
    (harmonic t i n).1,(harmonic t i n).2,(harmonic t i m).1,(harmonic t i m).2]
  constructor <;> ring
#print axioms tangent
#print axioms derivative
#print axioms harmonic
#print axioms diff_pair

end ADM.LapseShell.Phase
