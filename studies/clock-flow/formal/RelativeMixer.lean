import ClockFlow.RelativeRead

/-! A unitary on the two orthogonal copies sends the entire
stationary support exactly to the blank. It is its own inverse. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {G W : Obs J} {M : Obs I}

def root : ℂ := (Real.sqrt 2:ℂ)/2

theorem root_sq : root * root = 1/2 := by
  have p : (Real.sqrt 2:ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold root
  linear_combination p/4

theorem root_real : star root = root := by simp [root]

def core (X Y : Matrix J I ℂ) := (X+Y)*Xᴴ+(X-Y)*Yᴴ
def spare (X Y : Matrix J I ℂ) : Obs J := 1-(side X+side Y)
def mix (X Y : Matrix J I ℂ) : Obs J := root • core X Y + spare X Y

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem core_adj (X Y : Matrix J I ℂ) : (core X Y)ᴴ = core X Y := by
  simp only [core,conjTranspose_add,conjTranspose_sub,conjTranspose_mul,
    conjTranspose_conjTranspose,Matrix.add_mul,Matrix.sub_mul]
  abel

omit [Fintype J] [DecidableEq I] in
theorem mix_adj (X Y : Matrix J I ℂ) : (mix X Y)ᴴ = mix X Y := by
  rw [mix,conjTranspose_add,conjTranspose_smul,root_real,core_adj]
  simp [spare,side]

omit [DecidableEq J] in
theorem core_legs (h : Images X Y) :
    core X Y * X = X+Y ∧ core X Y * Y = X-Y := by
  constructor <;>
    simp only [core,Matrix.add_mul,Matrix.mul_assoc,h.left,h.right,h.away,h.other,
      Matrix.mul_zero,Matrix.mul_one,add_zero,zero_add]

omit [DecidableEq J] in
theorem core_square (h : Images X Y) : core X Y * core X Y = (2:ℂ) • (side X+side Y) := by
  conv_lhs => rhs; rw [core]
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_add,
    Matrix.mul_sub,(core_legs h).1,(core_legs h).2,Matrix.add_mul,Matrix.sub_mul,
    Matrix.add_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.sub_mul,side,side]
  module

theorem core_spare (h : Images X Y) : core X Y * spare X Y = 0 := by
  have b := on_side (opposite h)
  rw [add_comm] at b
  have a : Xᴴ * spare X Y=0 := by
    rw [spare,Matrix.mul_sub,Matrix.mul_one,on_side h,sub_self]
  have c : Yᴴ * spare X Y=0 := by
    rw [spare,Matrix.mul_sub,Matrix.mul_one,b,sub_self]
  rw [core,Matrix.add_mul _ _ (spare X Y),Matrix.mul_assoc,Matrix.mul_assoc,a,c,
    Matrix.mul_zero,Matrix.mul_zero,zero_add]

theorem mix_reversible (h : Images X Y) : Reversible (mix X Y) := by
  have a := complement (both_ok h)
  have b : spare X Y * core X Y = 0 := by
    have u : (spare X Y)ᴴ = spare X Y := a.1.eq
    simpa only [conjTranspose_mul,core_adj,u,conjTranspose_zero] using
      congrArg Matrix.conjTranspose (core_spare h)
  have f : spare X Y * spare X Y = spare X Y := a.2
  rw [Reversible,mix_adj,and_self,mix,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    core_spare h,b,f,smul_zero,add_zero,zero_add,root_sq,core_square h,spare]
  module

end ClockFlow.RelativeCode
