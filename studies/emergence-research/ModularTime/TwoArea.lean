import ModularTime.PlaneIntegrals

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Matrix

def shape (z : ℂ) : Pair :=
  !![(2+2*z-2*z^2+z^3)/3,(z^2-z^3)/3; z^2-z^3,z^3]

def transfer (t : ℝ) := shape (parameter t)⁻¹

theorem connection (s t : ℝ) : change (overlap s t) = transfer (t-s) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [change,weights,chart,overlap,between_value,transfer,
      shape,Nat.factorial,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem area_raw (z : ℂ) : (shape z).det = (z^4+2*z^3)/3 := by
  rw [Matrix.det_fin_two]
  simp [shape]
  ring

theorem area (t : ℝ) :
    (transfer t).det = parameter (2*t/3) / parameter t ^ 4 := by
  rw [transfer,area_raw]
  have n := nonzero t
  field_simp
  unfold parameter
  push_cast
  ring

theorem radius (x : ℝ) : ‖parameter x‖^2 = 1+x^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [parameter,pow_two]

def fidelity (x : ℝ) := (4 / (1+x^2)^3 + 5 / (1+x^2)^4)/9

theorem two_loop (x : ℝ) :
    ‖(transfer x).det‖^2 = fidelity x := by
  rw [area,norm_div,norm_pow,div_pow,radius,← pow_mul,mul_comm (4:ℕ),
    pow_mul,radius,fidelity]
  field_simp
  ring

theorem decreasing : StrictAntiOn fidelity (Ici 0) := by
  intro x hx y _ h
  have v : 1+x^2 < 1+y^2 := by nlinarith [show (0:ℝ) ≤ x from hx]
  have s : 0 < 1+x^2 := by positivity
  have k (n : ℕ) (m : n ≠ 0) := pow_lt_pow_left₀ v s.le m
  exact div_lt_div_of_pos_right (add_lt_add
    (div_lt_div_of_pos_left (by norm_num) (by positivity) (k 3 (by decide)))
    (div_lt_div_of_pos_left (by norm_num) (by positivity) (k 4 (by decide)))) (by norm_num)

end ModularTime.RayModel
end
