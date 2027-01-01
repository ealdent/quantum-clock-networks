import ClockFlow.MeterCharge

/-! Exchange two orthogonal isometric images and fix the rest.
The same conserved charges that intertwine both embeddings
are respected on the entire joint Hilbert space. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Reversible (U : Obs J) := Uᴴ * U = 1 ∧ U * Uᴴ = 1
def reflect (X Y : Matrix J I ℂ) : Obs J := 1 - (X-Y) * (X-Y)ᴴ

structure Images (X Y : Matrix J I ℂ) : Prop where
  left : Xᴴ*X=1
  right : Yᴴ*Y=1
  away : Xᴴ*Y=0

variable {X Y : Matrix J I ℂ}

omit [Fintype I] [DecidableEq J] in
theorem Images.other (h : Images X Y) : Yᴴ * X = 0 := by
  simpa using congrArg Matrix.conjTranspose h.away

omit [Fintype J] [DecidableEq I] in
theorem mirror (X Y : Matrix J I ℂ) : (reflect X Y)ᴴ = reflect X Y := by
  simp [reflect]

theorem Images.takes (h : Images X Y) : reflect X Y * X = Y := by
  rw [reflect,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,conjTranspose_sub,
    Matrix.sub_mul Xᴴ Yᴴ,h.left,h.other,sub_zero,Matrix.mul_one]
  abel

theorem Images.returns (h : Images X Y) : reflect X Y * Y = X := by
  rw [reflect,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,conjTranspose_sub,
    Matrix.sub_mul Xᴴ Yᴴ,h.away,h.right,zero_sub,Matrix.mul_neg,Matrix.mul_one]
  abel

theorem Images.square (h : Images X Y) : reflect X Y * reflect X Y = 1 := by
  calc
    _ = reflect X Y - reflect X Y * ((X-Y) * (X-Y)ᴴ) := by
      conv_lhs => rhs; rw [reflect]
      rw [Matrix.mul_sub,Matrix.mul_one]
    _ = reflect X Y - (Y-X) * (X-Y)ᴴ := by
      rw [← Matrix.mul_assoc,Matrix.mul_sub,h.takes,h.returns]
    _ = 1 := by rw [← neg_sub X Y,Matrix.neg_mul,reflect]; abel

theorem Images.reversible (h : Images X Y) : Reversible (reflect X Y) := by
  rw [Reversible,mirror]
  exact ⟨h.square,h.square⟩

omit [Fintype J] [DecidableEq I] in
theorem conserved {e : I → ℝ} {f : J → ℝ} (x : Across e f X) (y : Across e f Y) :
    Across f f (reflect X Y) := (Across.one _).sub ((x.sub y).mul (x.sub y).adjoint)

end ClockFlow.Meter
