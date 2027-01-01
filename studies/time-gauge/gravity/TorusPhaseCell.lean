import TorusPhaseBox

/-! # Physical bounds are exactly the coherent quadrature bounds -/
noncomputable section
namespace ADM.Quantum.TorusPhase
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open MeasureTheory TorusQuantum AntiWick
open LatticeAtlas (envelope)
open scoped Real ENNReal BigOperators
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width)

theorem mem_cell {d w t : ℝ} (hd : 0 < d) (hw : 0 < w) {z : ℂ} :
    z ∈ cell d w t ↔ |√2*d/w * z.re| ≤ t ∧ |√2*d*w * z.im| ≤ t := by
  rw [cell,mem_rectangle,abs_mul,abs_mul,abs_of_pos (show 0 < √2*d/w by positivity),
    abs_of_pos (show 0 < √2*d*w by positivity),
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hw]
  simp only [mul_comm,mul_left_comm]

theorem coef_normal : √2 * coef = 1 := by
  rw [coef,← mul_div_assoc,Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem cell_sum {d w t : ℝ} (hd : 0 < d) (hw : 0 < w) {z : ℂ} :
    coef • z ∈ cell d w t ↔ |d / w * z.re| ≤ t ∧ |d * w * z.im| ≤ t := by
  rw [mem_cell hd hw,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul]
  have h₁ : √2*d/w * (coef*z.re) = d/w * z.re := by
    linear_combination (d/w*z.re) * coef_normal
  have h₂ : √2*d*w * (coef*z.im) = d*w * z.im := by
    linear_combination (d*w*z.im) * coef_normal
  rw [h₁,h₂]

#print axioms mem_cell
#print axioms cell_sum

end ADM.Quantum.TorusPhase
