import ModularTime.FromOneTest
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Matrix
abbrev Pair := Matrix (Fin 2) (Fin 2) ℂ

def parameter (t : ℝ) : ℂ := 1 + t * Complex.I

theorem nonzero (t : ℝ) : parameter t ≠ 0 := by
  intro h
  have k := congrArg Complex.re h
  simp [parameter] at k

theorem pair_exp (s t : ℝ) :
    conj (pole (mark s)) + pole (mark t) = -parameter (t-s) := by
  unfold parameter pole mark
  simp only [map_sub,map_mul,map_one,map_div₀,map_neg,map_pow,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_one,map_ofNat,Complex.ofReal_sub]
  ring

def between (s t : ℝ) (n : ℕ) :=
  ∫ x, conj (wave (mark s) x) * (x:ℂ)^n * wave (mark t) x ∂line

theorem between_value (s t : ℝ) (n : ℕ) :
    between s t n = (n.factorial:ℂ) / (parameter (t-s))^(n+1) := by
  have h : (-parameter (t-s)).re = -1 := by simp [parameter]
  have a := values h n
  rw [neg_neg] at a
  rw [← a]
  apply integral_congr_ae
  filter_upwards with x
  rw [term,← pair_exp,add_mul,Complex.exp_add]
  simp only [wave,mark,Complex.ofReal_one,one_mul,← Complex.exp_conj,map_mul,Complex.conj_ofReal]
  ring

/-- The two columns are 2f-v and v for f = (1,w), v = (0,xw).
They are orthogonal with squared norms 6 and 2 respectively. -/
def chart : Pair := !![2,0;-1,1]
def weights : Pair := !![1/6,0;0,1/2]

def overlap (s t : ℝ) : Pair :=
  !![1+between s t 0,between s t 1;between s t 1,between s t 2]

def generator (s : ℝ) : Pair :=
  !![between s s 1,between s s 2;between s s 2,between s s 3]

def change (A : Pair) := weights * (chartᵀ * A * chart)

def op : Pair := !![1/3,-1/3;-1,3]

theorem compressed (s : ℝ) : change (generator s) = op ∧ change (overlap s s) = 1 := by
  constructor <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    norm_num [change,op,weights,chart,overlap,generator,between_value,
      parameter,Nat.factorial,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two]

end ModularTime.RayModel
end
