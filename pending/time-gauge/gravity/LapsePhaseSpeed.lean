import LapsePhaseRotor

/-! # The angular speed detects the metric-independent lapse covector -/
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

variable (b : R) (i : Fin 3)

theorem speed_formula : speed (rotor b) i = chart.d i b * (1 + (rotor b).x) := by
  let t := rotor b
  have hs : b * t.y = 1 - t.x := turn_y b
  have h := congrArg (chart.d i) (turn_x b)
  rw [Derivation.leibniz,map_add,Derivation.map_one_eq_zero,zero_add,smul_eq_mul,smul_eq_mul,
    (derivative (rotor b) i).1,(derivative (rotor b) i).2] at h
  change b * -(speed t i * t.y) + (1+t.x)*chart.d i b = speed t i*t.x at h
  change speed t i = chart.d i b * (1+t.x)
  calc
    _ = speed t i * t.x + speed t i * (b * t.y) := by rw [hs]; ring
    _ = _ := by rw [← h]; ring

theorem speed_ne (x : Point) (h : eval x (chart.d i b) ≠ 0) :
    eval x (speed (rotor b) i) ≠ 0 := by
  rw [speed_formula,map_mul]
  refine mul_ne_zero h fun e => ?_
  have hx := congrArg (eval x) (turn_x b)
  have hy := congrArg (eval x) (turn_y b)
  rw [map_mul,e,mul_zero] at hx
  rw [map_mul,← hx,mul_zero,map_sub,map_one] at hy
  rw [map_add,map_one] at e
  linarith

/-- At one spatial point the inverse-metric coefficient in the normal
bracket has a nonzero covector to contract with. -/
def nonparallel (l m : R) (i : Fin 3) (x : Point) :=
  eval x (l * chart.d i m - m * chart.d i l) ≠ 0

theorem ratio_rate {l m e : R} {x : Point} (hp : nonparallel l m i x)
    (he : eval x e ≠ 0) (h : l*b*e = m*e) :
    eval x (chart.d i b) ≠ 0 := by
  have hm := mul_right_cancel₀ he (show eval x (l*b) * eval x e = eval x m * eval x e by
    rw [← map_mul,h,map_mul])
  have hr := congrArg (chart.d i) h
  simp only [Derivation.leibniz,smul_eq_mul] at hr
  have hv := congrArg (eval x) hr
  rw [map_mul] at hm
  intro hd
  apply hp
  simp only [map_add,map_mul,map_sub,hd,← hm,mul_zero] at hv ⊢
  apply mul_right_cancel₀ he
  linear_combination -(eval x l) * hv
#print axioms speed_formula
#print axioms speed_ne
#print axioms ratio_rate

end ADM.LapseShell.Phase
