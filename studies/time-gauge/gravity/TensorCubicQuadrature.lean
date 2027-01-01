import TensorCubicVertex
import DeSitterTriad

/-! # All eight real Einstein coefficients on the position-operator domain -/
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

def side (i : Fin 2) : Triad.Side := if i = 0 then .sin else .cos

def coefficient (g : Triad) (i j l : Fin 2) :=
  vertex (planeMode g.a (TensorForm.shift i)) (planeMode g.b (TensorForm.shift j))
    (planeMode g.d (TensorForm.shift l))

def forcing (g : Triad) (e : Catalog) (c t : ℝ) : Space :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2,
    (coefficient g i j l:ℂ) • g.readings e c t (side i).mode (side j).mode (side l).mode

theorem signs (g : Triad) (i j l : Fin 2) :
    coefficient g i j l =
    if i = 1 ∧ j = 1 ∧ l = 1 then V g else
    if i = 0 ∧ j = 0 ∧ l = 1 then -V g else
    if i = 0 ∧ j = 1 ∧ l = 0 then V g else
    if i = 1 ∧ j = 0 ∧ l = 0 then V g else 0 := by
  rw [coefficient,V_phase]
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    norm_num [TensorForm.shift,add_halves,Real.sin_sub,Real.sin_add,Real.sin_pi_div_two,
      Real.cos_pi_div_two]

theorem forcing_eq (g : Triad) (e : Catalog) (c t : ℝ) :
    forcing g e c t = (V g:ℂ) • (g.source e c t).val := by
  simp [forcing,Fin.sum_univ_two,signs,side,Triad.Side.mode,Triad.source,Triad.vertex,
    Triad.cosines,smul_add,smul_sub]
  abel

theorem forcing_overlap (g : Triad) (e : Catalog) (hc : c ≠ 0) (t : ℝ) :
    ⟪(g.excited e c t).val,forcing g e c t⟫_ℂ =
      (V g:ℂ) * multiplier c (frequencies g) * product (frequencies g) c t := by
  rw [forcing_eq,inner_smul_right,mul_assoc,← matrix_element g e hc]
  rfl

#print axioms signs
#print axioms forcing_eq
#print axioms forcing_overlap
#print axioms Triad.realized

end ADM.Quantum.HJ.TensorCubic
