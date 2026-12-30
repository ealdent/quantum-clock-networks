import ModularTime.BarePlanes

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Matrix
def middle (y : ℂ) : Pair := !![11/12-y/12, 1/12-y/12; 1/4-y/4, -1/4-y/4]
def crossed (y : ℂ) : Pair := !![8/9, 1/12+y/9;1/4-y/3,1/6]

theorem mid {y : ℂ} (h : y*y = -1) :
    shape ((1-y)/2) = middle y := by
  have e : ((1-y)/2)^2 = -y/2 := by linear_combination h/4
  have k : ((1-y)/2)^3 = -(1+y)/4 := by rw [pow_succ,e];linear_combination h/4
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [shape,middle,k,e] <;> ring

theorem cross {y : ℂ} (h : y*y = -1) : middle y * middle (-y) = crossed y := by
  have r : y^2 = -1 := by rw [sq,h]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [middle,crossed,mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> rw [r] <;> ring

theorem unit_inv {y : ℂ} (h : y*y = -1) : (1+y)⁻¹ = (1-y)/2 := by
  apply inv_eq_of_mul_eq_one_right
  linear_combination -h/2

def loop (t : ℝ) := transfer t * transfer (-t)

theorem loops : loop 1 = crossed Complex.I ∧ loop (-1) = crossed (-Complex.I) := by
  have a := Complex.I_mul_I
  have b : (-Complex.I)*(-Complex.I) = -1 := by simp
  have u : transfer 1 = middle Complex.I := by
    rw [transfer,parameter,Complex.ofReal_one,one_mul,unit_inv a,mid a]
  have v : transfer (-1) = middle (-Complex.I) := by
    rw [transfer,parameter,Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,unit_inv b,mid b]
  constructor
  · rw [loop,u,v,cross a]
  rw [loop,neg_neg,v,u,← cross b,neg_neg]

end ModularTime.RayModel
end
