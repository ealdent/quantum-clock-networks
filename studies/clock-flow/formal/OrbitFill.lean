import ClockFlow.OrbitDefect

/-! A linear equation fills in a partial isometry. The missing part
lands exactly in the orthogonal complement of the specified outputs. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}

theorem defect_norm (v : isPart V) {z : ℂ} (k : star z*z=1)
    (h : z • W = defect Vᴴ + Vᴴ*W) :
    (defect V * W)ᴴ*(defect V * W)=defect Vᴴ := by
  have g : Wᴴ*W = defect Vᴴ + (Wᴴ*V)*(Vᴴ*W) := by
    calc
      _ = (z • W)ᴴ * (z • W) := by
        rw [conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,k,one_smul]
      _ = _ := by
        have y : V*defect Vᴴ=0 := by simpa using v.adj.right_zero
        rw [h,conjTranspose_add,defect_herm,conjTranspose_mul,conjTranspose_conjTranspose,
          Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,v.adj.idempotent,
          ← Matrix.mul_assoc (defect Vᴴ),v.adj.left_zero,Matrix.zero_mul,add_zero,
          Matrix.mul_assoc _ V (defect Vᴴ),y,Matrix.mul_zero,zero_add]
  rw [conjTranspose_mul,defect_herm,Matrix.mul_assoc,← Matrix.mul_assoc (defect V),
    v.idempotent,defect,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,g,
    Matrix.mul_assoc V,← Matrix.mul_assoc Wᴴ V,add_sub_cancel_right]

theorem defect_fill (v : isPart V) (s : selfClosed S) (a : V ∈ central S) :
    ∃ Y, Y ∈ central S ∧ Yᴴ*Y=defect Vᴴ ∧ Vᴴ*Y=0 ∧ Y*defect Vᴴ=Y := by
  have b := central_adj s a
  obtain ⟨z,R,k,r,m⟩ := resolvent b
  let W := R * defect Vᴴ
  have t : z • W = defect Vᴴ + Vᴴ*W := by
    have h := congrArg (fun A => A * defect Vᴴ) m
    dsimp only at h
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc Vᴴ,
      Matrix.smul_mul,Matrix.one_mul,sub_eq_iff_eq_add] at h
    exact h
  exact ⟨_,central_mul (defect_here a s) (central_mul r (defect_here b s)),
    defect_norm v k t,by rw [← Matrix.mul_assoc,v.right_zero,Matrix.zero_mul],
    by rw [Matrix.mul_assoc,Matrix.mul_assoc R,v.adj.idempotent]⟩

end ClockFlow.Conserving
