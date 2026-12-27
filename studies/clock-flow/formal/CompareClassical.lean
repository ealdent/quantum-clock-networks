import ClockFlow.CompareCompatible

/-! For sums of errors at most one, the errors of two commuting
accounts can lie on disjoint parts of the same mixed bit. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {a b c d x y e f : ℝ} {P F : Qubit}

def red := spin (-1) 0
theorem red_proj : IsStarProjection red := spin_proj (by norm_num)

def redBlue (x y : ℝ) := x • north+y • red

theorem color_mass (x y : ℝ) : mass (redBlue x y)=x+y := by
  rw [← dot_max,dot_symm,redBlue,add_score,scale_score,scale_score,dot_symm,
    dot_symm (1:Qubit) red,dot_max,dot_max,red,north,spin_mass,spin_mass]
  ring

theorem color_positive (u : 0 ≤ x) (v : 0 ≤ y) : 0 ≤ redBlue x y :=
  add_nonneg (smul_nonneg u north_proj.nonneg) (smul_nonneg v red_proj.nonneg)

theorem color_north (x y : ℝ) : dot (redBlue x y) north=x := by
  rw [dot_symm,redBlue,add_score,scale_score,scale_score,north,red,spin_dot,spin_dot]
  ring

theorem color_red (x y : ℝ) : dot (redBlue x y) red=y := by
  rw [dot_symm,redBlue,add_score,scale_score,scale_score,north,red,spin_dot,spin_dot]
  ring

def first (e : ℝ) (i : Bool) := if i then redBlue 0 (1-e) else redBlue e 0
def second (e f : ℝ) (i : Bool) := if i then redBlue e (1-e-f) else redBlue 0 f
def accepts (i : Bool) := if i then red else north

theorem first_ok (h : e ∈ Set.Icc (0:ℝ) 1) : source (first e) (redBlue e (1-e)) := by
  refine ⟨?_,?_,by rw [color_mass];ring⟩
  · intro i
    cases i
    · exact color_positive h.1 le_rfl
    exact color_positive le_rfl (sub_nonneg.mpr h.2)
  rw [Fintype.sum_bool]
  simp [first,redBlue,add_comm]

theorem second_ok (h : 0 ≤ e) (k : 0 ≤ f) (v : e+f≤1) :
    source (second e f) (redBlue e (1-e)) := by
  refine ⟨?_,?_,by rw [color_mass];ring⟩
  · intro i
    cases i
    · exact color_positive le_rfl k
    exact color_positive h (by linarith)
  rw [Fintype.sum_bool]
  simp only [second,if_true,Bool.false_eq_true,if_false,redBlue,zero_smul,zero_add]
  module

end ClockFlow.Recall
