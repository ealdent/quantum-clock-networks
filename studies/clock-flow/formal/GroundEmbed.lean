import ClockFlow.GroundDevice

/-! All density matrices on the stationary support, including
their cross terms between the two orthogonal sides. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder ComplexConjugate
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {X Y : Matrix J I ℂ} {M : Obs I} {W G : Obs J}

def carriedBy (G W : Obs J) := G * W * G = W

def embed (X Y : Matrix J I ℂ) (M : Obs I) : Obs J :=
  (1/2:ℂ) • ((X+Y) * M * (X+Y)ᴴ)

def content (X : Matrix J I ℂ) (W : Obs J) : Obs I :=
  (2:ℂ) • (Xᴴ * W * X)

theorem embed_density (h : Images X Y) (d : density M) : density (embed X Y M) := by
  refine ⟨(d.1.mul_mul_conjTranspose_same _).smul (by simp : (0:ℂ) ≤ 1/2),?_⟩
  rw [embed,trace_smul,trace_mul_comm,← Matrix.mul_assoc,same_length h,
    Matrix.smul_mul,Matrix.one_mul,trace_smul,d.2]
  norm_num

theorem embedded (h : Images X Y) (M : Obs I) :
    carriedBy (plane X Y) (embed X Y M) := by
  have a : (X+Y)ᴴ * plane X Y = (X+Y)ᴴ := by
    simpa only [conjTranspose_mul,(plane_herm X Y).eq] using
      congrArg Matrix.conjTranspose (graph_fixed h)
  rw [carriedBy,embed,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,graph_fixed h,Matrix.mul_assoc,a]

theorem same_input (h : Images X Y) (M : Obs I) : content X (embed X Y M) = M := by
  rw [content,embed,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_add,h.left,h.away,add_zero,Matrix.one_mul,
    Matrix.mul_assoc,conjTranspose_add,Matrix.add_mul Xᴴ Yᴴ,h.left,h.other,
    add_zero,Matrix.mul_one]
  module

theorem full_input (h : Images X Y) (w : carriedBy (plane X Y) W) :
    embed X Y (content X W) = W := by
  have a : (X+Y)*Xᴴ * plane X Y = plane X Y := by
    rw [Matrix.mul_assoc,← (plane_herm X Y).eq,← conjTranspose_mul,on_left h,
      conjTranspose_smul,Matrix.mul_smul,plane]
    simp
  have b : plane X Y * (X*(X+Y)ᴴ) = plane X Y := by
    rw [← Matrix.mul_assoc,on_left h,Matrix.smul_mul,plane]
  calc
    _ = ((X+Y)*Xᴴ) * W * (X*(X+Y)ᴴ) := by
      simp only [embed,content,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
      module
    _ = W := by
      conv_lhs => rw [← show plane X Y * W * plane X Y = W from w]
      rw [← Matrix.mul_assoc _ _ (plane X Y),← Matrix.mul_assoc _ _ W,a,
        Matrix.mul_assoc _ (plane X Y),b]
      exact w

end ClockFlow.GroundRelation
