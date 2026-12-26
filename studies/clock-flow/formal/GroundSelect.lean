import ClockFlow.GroundAttain

/-! A projective selection of the blank succeeds on half
the ground state and puts exactly half of that branch outside it. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {X Y : Matrix J I ℂ} {M : Obs I} {W : Obs J}

def onlySide (X : Matrix J I ℂ) (M : Obs I) := X * M * Xᴴ

theorem side_density (x : Xᴴ*X=1) (d : density M) : density (onlySide X M) := by
  refine ⟨d.1.mul_mul_conjTranspose_same X,?_⟩
  rw [onlySide,trace_mul_cycle,x,Matrix.one_mul,d.2]

theorem projected (x : Xᴴ*X=1) (M : Obs I) : carriedBy (side X) (onlySide X M) := by
  rw [carriedBy,side,onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc X Xᴴ X,x,Matrix.mul_one,Matrix.mul_assoc _ Xᴴ X,x,Matrix.mul_one]

theorem content_density (h : Images X Y) (d : density W) (s : carriedBy (plane X Y) W) :
    density (content X W) := by
  refine ⟨(d.1.conjTranspose_mul_mul_same X).smul (by simp : (0:ℂ) ≤ 2),?_⟩
  have a := congrArg Matrix.trace (full_input h s)
  rw [embed,trace_smul,trace_mul_cycle,same_length h,Matrix.smul_mul,Matrix.one_mul,
    trace_smul,smul_eq_mul,smul_eq_mul,d.2] at a
  linear_combination a

theorem click (h : Images X Y) (d : density W) (s : carriedBy (plane X Y) W) :
    trace (side X * W) = 1/2 := by
  have a := (content_density h d s).2
  rw [content,trace_smul,smul_eq_mul,trace_mul_cycle] at a
  unfold side
  linear_combination a/2

omit [DecidableEq I] in
theorem selected_state (X : Matrix J I ℂ) (W : Obs J) :
    (2:ℂ) • (side X * W * side X) = onlySide X (content X W) := by
  simp only [onlySide,content,side,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem loses_half (h : Images X Y) (d : density M) :
    trace (plane X Y * onlySide X M) = 1/2 := by
  rw [onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,(balanced h).2.1,Matrix.smul_mul,Matrix.one_mul,trace_smul,d.2]
  simp

theorem back_to_ground (h : Images X Y) (M : Obs I) :
    (2:ℂ) • (plane X Y * onlySide X M * plane X Y) = embed X Y M := by
  have a : Xᴴ * plane X Y = ((1/2:ℂ) • (X+Y))ᴴ := by
    rw [← on_left h,conjTranspose_mul,(plane_herm X Y).eq]
  rw [onlySide,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Xᴴ,
    on_left h,a,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    embed]
  simp

end ClockFlow.GroundRelation
