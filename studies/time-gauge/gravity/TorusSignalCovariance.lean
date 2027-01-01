import TorusSignalLinear
import TorusSignalSeparate

/-! # The neutral combination is a projector onto the momentum part of the cubic jet -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Signal
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open LatticeCharge (Site)
namespace Gaussian
variable (j : Site)

def gram (i k : Fin 4) : ℝ := if i=k ∧ 2 ≤ i.val then 2 else 0

theorem pulse_cov (i k : Fin 4) :
    (∫ z, kernel j z * (pulse j i z * pulse j k z) ∂law AllMode) = gram i k := by
  apply Complex.ofReal_injective
  have hi : Integrable (fun z => kernel j z * (pulse j i z * pulse j k z)) (law AllMode) :=
    ((kernel_good j).mul ((pulse_good j i).mul (pulse_good j k))).int
  rw [← weighted_eq j hi,show (fun z => ((pulse j i z * pulse j k z : ℝ) : ℂ)) =
      (fun z => (pulse j i z : ℂ)) * (fun z => (pulse j k z : ℂ)) by
        funext z; rw [Pi.mul_apply,Complex.ofReal_mul],
    pulse_eq,pulse_eq,weighted_linear]
  have T₂ (r : Fin 4) : table r 2 = ![(1:ℂ)/2,Complex.I/2,Complex.I/2,-1/2] r := by
    fin_cases r <;> rfl
  have T₃ (r : Fin 4) : table r 3 = ![(1:ℂ)/2,-Complex.I/2,Complex.I/2,1/2] r := by
    fin_cases r <;> rfl
  rw [T₂,T₃,T₂,T₃]
  fin_cases i <;> fin_cases k <;> norm_num [table,gram] <;> ring_nf
  norm_num

theorem sees_pulse (i : Fin 4) : Measurable[sees (pairSet j)] (pulse j i) := by
  letI := sees (pairSet j)
  fin_cases i
  · exact Complex.measurable_re.comp ((pair_left j).add (pair_right j))
  · exact Complex.measurable_im.comp ((pair_left j).sub (pair_right j))
  · exact Complex.measurable_im.comp ((pair_left j).add (pair_right j))
  exact (Complex.measurable_re.comp ((pair_left j).sub (pair_right j))).neg

/-- An arbitrary homogeneous momentum component drops out after measuring Re z. -/
theorem shear_cov (g : Fin 5) (x y : ℝ) :
    (∫ z, (shear g z).re * ((shear g z).re * x + (shear g z).im * y) ∂law AllMode) = x / 2 := by
  apply Complex.ofReal_injective
  have hi : Integrable (fun z => (shear g z).re *
      ((shear g z).re * x + (shear g z).im * y)) (law AllMode) :=
    ((Good.re _).mul (((Good.re _).mul (Good.const x)).add ((Good.im _).mul (Good.const y)))).int
  let a : AllMode := .inl g
  let b : AllMode := .inl (if g = 0 then 1 else 0)
  have hab : a ≠ b := by simp [a,b]; split <;> simp_all
  have e : (fun z => (( (shear g z).re *
      ((shear g z).re * x + (shear g z).im * y) : ℝ) : ℂ)) =
       (((x:ℂ) - Complex.I*y)/4) • mon a b 2 0 0 0 +
       ((x:ℂ)/2) • mon a b 1 0 1 0 +
       (((x:ℂ) + Complex.I*y)/4) • mon a b 0 0 2 0 := by
    funext z
    simp [Pi.add_apply,Pi.smul_apply,mon,a,shear,Complex.re_eq_add_conj,
      Complex.im_eq_sub_conj,div_eq_mul_inv,Complex.inv_I]
    ring
  rw [← avg_real hi,e]
  simp only [map_add,map_smul,smul_eq_mul,mon_rule hab]
  norm_num [val]

#print axioms shear_cov
#print axioms pulse_cov
end Gaussian
end ADM.Quantum.AntiWick.Infinite.Signal
