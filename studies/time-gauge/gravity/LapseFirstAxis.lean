import LapseFirstSupport
import HalfLapseBrackets
import TorusExact

/-! # Spatial covariance acts on a lapse of any density weight -/
noncomputable section
namespace ADM.LapseShell.First
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Torus TorusSpace Phase Quantum Dual MeasureTheory Finset
open scoped Real
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

def axis (i : Fin 3) (a : R) : Vec R := fun j => if j = i then a else 0

theorem axis_rate (w : ℝ) (i : Fin 3) (a f : R) :
    Half.rate w (axis i a) f = a * chart.d i f + w • (chart.d i a * f) := by
  have he : chart.dir (axis i a) f = a * chart.d i f := by
    rw [Electric.Chart.dir,sum_eq_single i]
    · simp [axis]
    · intro j _ hj
      simp [axis,hj]
    · simp
  have hd : chart.div (axis i a) = chart.d i a := by
    rw [Electric.Chart.div,sum_eq_single i]
    · simp [axis]
    · intro j _ hj
      simp [axis,hj]
    · simp
  rw [Half.rate,he,hd]

def wedge (i : Fin 3) (f g : R) := f * chart.d i g - g * chart.d i f

theorem rotation (i : Fin 3) : wedge i (cs i) (sn i) = 1 := by
  simp only [wedge,d_cs,d_sn,ite_true]
  convert TorusSpace.circle i using 1
  ring

theorem product (i : Fin 3) (f a b : R) :
    wedge i (a * f) (b * f) = f^2 * wedge i a b := by
  simp only [wedge,Derivation.leibniz,smul_eq_mul]
  ring

theorem dilation (w : ℝ) (i : Fin 3) (f : R) :
    cs i * wedge i f (Half.rate w (axis i (cs i)) f) +
    sn i * wedge i f (Half.rate w (axis i (sn i)) f) -
    wedge i f (Half.rate w (axis i 1) f) = -(w • (f^2)) := by
  simp only [axis_rate,d_cs,d_sn,ite_true,Derivation.map_one_eq_zero,one_mul,
    zero_mul,smul_zero,add_zero,wedge,map_add,Derivation.map_smul,map_neg,Derivation.leibniz,smul_eq_mul]
  apply eval_ext
  intro x
  have h := congrArg (eval x) (TorusSpace.circle i)
  simp only [map_pow,map_add,map_mul,map_smul,map_neg,map_sub,map_one,smul_eq_mul] at h ⊢
  linear_combination (eval x f * eval x (chart.d i (chart.d i f)) -
    eval x (chart.d i f)^2 - w * eval x f ^ 2) * h

#print axioms axis_rate
#print axioms rotation
#print axioms product
#print axioms dilation

end ADM.LapseShell.First
