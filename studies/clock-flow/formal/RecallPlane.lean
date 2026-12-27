import ClockFlow.RecallExact
import ClockFlow.RecallCommute

/-! Real qubit projections and their overlaps. These examples have
no external clock and allow any scalar Hamiltonian. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
abbrev Qubit := Operator (Fin 2)
variable {a b c d x y e f : ℝ} {P F : Qubit}

def spin (a b : ℝ) : Qubit :=
  !![↑((1+a)/2),↑(b/2); ↑(b/2),↑((1-a)/2)]

theorem spin_sum (a b : ℝ) : spin a b+spin (-a) (-b)=1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [spin] <;> ring

theorem spin_herm (a b : ℝ) : (spin a b).IsHermitian := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [spin]

theorem spin_proj (h : a^2+b^2=1) : IsStarProjection (spin a b) := by
  refine ⟨?_,spin_herm a b⟩
  change spin a b * spin a b=_
  have k : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast h
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [spin,Matrix.mul_apply,Fin.sum_univ_two] <;> first | ring1 | linear_combination (1/4:ℂ) * k

theorem spin_mass (a b : ℝ) : mass (spin a b)=1 := by
  norm_num [mass,Matrix.trace,Fin.sum_univ_two,spin]
  ring

theorem spin_dot (a b c d : ℝ) :
    dot (spin a b) (spin c d)=(1+a*c+b*d)/2 := by
  have h : trace (spin a b*spin c d)=↑((1+a*c+b*d)/2) := by
    norm_num [Matrix.trace,Fin.sum_univ_two,spin,Matrix.mul_apply]
    ring
  rw [dot,h,Complex.ofReal_re]

def north := spin 1 0
theorem north_proj : IsStarProjection north := spin_proj (by norm_num)

theorem north_part (a b : ℝ) : north * spin a b * north = ((1+a)/2) • north := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [north,spin,Matrix.mul_apply,Fin.sum_univ_two,Complex.real_smul]

end ClockFlow.Recall
