import SplitRepeatStencil
import SplitTree
import SplitADMContinuum

/-! # A pure ADM triple with zero classical value and a fifth-power quantum defect -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

def triple : SplitLimit.Tree Slot := .fork (SplitADM.D e0) (.fork (SplitADM.D e0) (C 1))

theorem triple_classical : triple.continuum = 0 := by
  have h : lapseRate e0 1 = 0 := by
    simp [lapseRate,Electric.Chart.dir,Electric.Chart.div,deriv_e0]
  have k : lapseRate e0 0 = 0 := by simp [lapseRate,Electric.Chart.dir]
  rw [triple,Tree.fork_congr rfl (DC e0 1),DC,h,k]
  funext x
  simp only [C,Tree.continuum,Expr.functional,normal,Expr.value,map_zero,zero_mul]
  rfl

def slope : ℝ := (Nat.factorial 8:ℝ) * (9/4) / (2 * Real.pi) ^ 2

theorem slope_pos : 0 < slope := by
  have h := Nat.factorial_pos 8
  unfold slope
  positivity

theorem triple_test (j : ℕ) :
    tested (W.quantum j triple) = ((slope * (side j:ℝ)^5 : ℝ) : ℂ) := by
  simp only [triple,SplitADM.D,C,W.quantum]
  change tested (nested (W.action (SplitADM.shift e0) j) (uniform j)) = _
  rw [←stencil_action,double_trace _ _ (stencil_zero _),stencil_noise (W.index_ge j)]
  simp only [slope, W.side_eq, count, mesh, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat,
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem triple_diverges :
    Tendsto (fun j => (tested (W.quantum j triple)).re) atTop atTop := by
  simp only [triple_test,Complex.ofReal_re]
  have h : Tendsto (fun j => (side j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Wave.Cube.side_tendsto
  exact Tendsto.const_mul_atTop slope_pos ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp h)

#print axioms triple_classical
#print axioms slope_pos
#print axioms triple_test
#print axioms triple_diverges

end ADM.Split.Repeat
