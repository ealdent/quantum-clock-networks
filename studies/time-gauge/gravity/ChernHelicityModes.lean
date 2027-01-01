import ChernHelicityBlock
import ShiftModes
import HJTensor

/-! Arbitrary phase quadratures in each of the two transverse polarizations.
The orientation is fixed by the (0,1,2) frame and the sign in the Chern label. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value
open ShiftBound (partner partner_eval d_mode d_partner)

def quadrature (k : ℕ) (a b : ℝ) : R := a • partner k + b • mode k

def tensor (k : ℕ) (a b c d : ℝ) : Tensor R :=
  shear (quadrature k a b) (quadrature k c d)

def direction (k : ℕ) (a b c d : ℝ) : Fields J :=
  pack (tensor k a b c d, 0)

/-- For e = ±1 the plus polarization is cos(k x₀) and the cross is e sin(k x₀). -/
def circular (k : ℕ) (e : ℝ) : Fields J := direction k 1 0 0 e

theorem axial_quadrature (k : ℕ) (a b : ℝ) : Axial chart (quadrature k a b) := by
  intro i hi
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (quadrature k a b) x 0
  simp only [zero_smul, add_zero] at h
  have e (t : ℝ) : eval (x + t • axis i) (quadrature k a b) =
      eval x (quadrature k a b) := by
    simp [quadrature,mode_eval,partner_eval,axis,hi]
  simp_rw [e] at h
  rw [map_zero]
  exact h.unique (hasDerivAt_const _ _)

theorem transverse (k : ℕ) (a b c d : ℝ) :
    Sym (tensor k a b c d) ∧ pair delta (tensor k a b c d) = 0 ∧
      divT chart (tensor k a b c d) = 0 :=
  ⟨shear_sym _ _,shear_trace _ _,shear_div (axial_quadrature _ _ _) (axial_quadrature _ _ _)⟩

theorem d2 (k : ℕ) (a b : ℝ) : chart.d 0 (chart.d 0 (quadrature k a b)) =
    -((k:ℝ)^2) • quadrature k a b := by
  simp only [quadrature,map_add,Derivation.map_smul,d_mode,d_partner,smul_add,smul_smul]
  congr 2 <;> ring

theorem tensor_laplacian (k : ℕ) (a b c d : ℝ) (i j : I) :
    ∑ l, chart.d l (chart.d l (tensor k a b c d i j)) =
      -((k : ℝ)^2) • tensor k a b c d i j := by
  have h (a b : ℝ) : ∑ l, chart.d l (chart.d l (quadrature k a b)) =
      -((k : ℝ)^2) • quadrature k a b := by
    rw [Fin.sum_univ_three, d2,axial_quadrature _ _ _ 1 (by decide),
      axial_quadrature _ _ _ 2 (by decide),map_zero,map_zero,add_zero,add_zero]
  fin_cases i <;> fin_cases j <;> simp [tensor,shear,Finset.sum_neg_distrib,h]

/-- The same modes diagonalize the actual ADM curvature-gradient Hessian. -/
theorem potential_hessian (k : ℕ) (a b c d : ℝ) :
    region.hess (flat 0) (HJ.U 1) (direction k a b c d) =
      ((k:ℝ)^2/2) • direction k a b c d := by
  obtain ⟨hs,ht,hd⟩ := transverse k a b c d
  exact U_hess_transverse hs ht hd (tensor_laplacian k a b c d)

theorem wronskian (k : ℕ) (a b c d : ℝ) :
    chart.d 0 (quadrature k a b) * chart.d 0 (chart.d 0 (quadrature k c d)) -
    chart.d 0 (quadrature k c d) * chart.d 0 (chart.d 0 (quadrature k a b)) =
      ((k:ℝ)^3*(a*d-b*c)) • (1:R) := by
  rw [d2,d2]
  apply eval_ext
  intro x
  simp only [quadrature,map_add,Derivation.map_smul,d_mode,d_partner,map_sub,map_mul,
    map_smul,smul_eq_mul,map_one,mode_eval,partner_eval]
  linear_combination (k:ℝ)^3*(a*d-b*c) * Real.sin_sq_add_cos_sq ((k:ℝ)*x 0)

def hessian (v : Fields J) : ℝ := pairing (region.hess (flat 0) label v) v

theorem hessian_mode (k : ℕ) (a b c d : ℝ) :
    hessian (direction k a b c d) = 2 * (k:ℝ)^3 * (a*d-b*c) := by
  rw [hessian,direction,tensor,hessian_shear (axial_quadrature _ _ _) (axial_quadrature _ _ _),
    wronskian,map_smul,avg_one,smul_eq_mul,mul_one,mul_assoc]

theorem hessian_circular (k : ℕ) (e : ℝ) :
    hessian (circular k e) = 2 * (k:ℝ)^3 * e := by
  rw [circular,hessian_mode,one_mul,zero_mul,sub_zero]

theorem hessian_signs {k : ℕ} (hk : 0 < k) :
    0 < hessian (circular k 1) ∧ hessian (circular k (-1)) < 0 := by
  rw [hessian_circular,hessian_circular,mul_one,mul_neg_one]
  constructor
  · positivity
  · exact neg_lt_zero.mpr (by positivity)

theorem direction_sine (k : ℕ) (a b : ℝ) :
    direction k 0 a 0 b = polarizedMode k a b := by
  have e : polarization k a b = fun i j => shear a b i j • mode k := rfl
  rw [direction,polarizedMode,e]
  congr 2
  funext i j
  fin_cases i <;> fin_cases j <;> simp [tensor,shear,quadrature]

theorem hessian_sine (k : ℕ) (a b : ℝ) : hessian (polarizedMode k a b) = 0 := by
  rw [← direction_sine,hessian_mode,zero_mul,mul_zero,sub_zero,mul_zero]

#print axioms transverse
#print axioms potential_hessian
#print axioms hessian_mode
#print axioms hessian_signs
#print axioms hessian_sine
end ADM.Quantum.Chern.Helicity
