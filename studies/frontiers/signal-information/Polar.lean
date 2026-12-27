import Frontiers.signal_information.extensions.BlockBound

/-! An explicit polar contraction, including singular products.
The diagonal inverse is zero on the kernel. No invertibility, choice
of an external purification or lower bound on eigenvalues. -/
namespace SignalRead
open SignalInfo Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E]

def nuclear (X : CMat E) := (CFC.sqrt (Xᴴ * X)).trace.re
def root (A B : CMat E) := nuclear (CFC.sqrt A * CFC.sqrt B)

def inBasis (V : Frame E) (s : E → ℝ) := V.val * D s * V.valᴴ

theorem inBasis_mul (V : Frame E) (s t : E → ℝ) :
    inBasis V s * inBasis V t = inBasis V (fun i => s i * t i) := by
  have e : D s * D t = D (fun i => s i * t i) := by simp [D,diagonal_mul_diagonal]
  unfold inBasis
  rw [Matrix.mul_assoc,← Matrix.mul_assoc V.valᴴ, ← Matrix.mul_assoc V.valᴴ,left,
    Matrix.one_mul,Matrix.mul_assoc V.val,← Matrix.mul_assoc (D _),e,← Matrix.mul_assoc]

theorem inBasis_star (V : Frame E) (s : E → ℝ) : (inBasis V s)ᴴ = inBasis V s := by
  simp only [inBasis,conjTranspose_mul,conjTranspose_conjTranspose,ds,Matrix.mul_assoc]

theorem inBasis_pos (V : Frame E) {s : E → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (inBasis V s).PosSemidef := by
  have a : (D s).PosSemidef := posSemidef_diagonal_iff.mpr fun i =>
    Complex.nonneg_iff.mpr (by simp [hs])
  exact a.mul_mul_conjTranspose_same _

theorem partial_norm (W : CMat E) (a : (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ) :
    ‖W‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (W * Wᴴ)
  rw [conjTranspose_mul,conjTranspose_conjTranspose,a] at h
  have n := l2_opNorm_conjTranspose_mul_self Wᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose] at n
  have z : ‖W * Wᴴ‖ ≤ 1 := by nlinarith
  nlinarith

theorem polar (X : CMat E) : ∃ R : CMat E, ‖R‖ ≤ 1 ∧ (X * R).trace.re = nuclear X := by
  have ps := posSemidef_conjTranspose_mul_self X
  let V := ps.isHermitian.eigenvectorUnitary
  let q := ps.isHermitian.eigenvalues
  let s := fun i => Real.sqrt (q i)
  let b := fun i => (s i)⁻¹
  let Y := inBasis V b
  have sq (i : E) : s i * s i = q i := Real.mul_self_sqrt (ps.eigenvalues_nonneg i)
  have e : Xᴴ * X = inBasis V q := spec ps.isHermitian
  have f : CFC.sqrt (Xᴴ * X) = inBasis V s :=
    CFC.sqrt_unique (by rw [inBasis_mul,funext sq,e])
      (inBasis_pos V (s:=s) (fun _ => Real.sqrt_nonneg _)).nonneg
  have r (i : E) : b i * q i = s i := by
    rw [← sq]
    by_cases z : s i = 0
    · simp [z]
    · rw [← mul_assoc,inv_mul_cancel₀ z,one_mul]
  have g : Y * (Xᴴ * X) = inBasis V s := by
    rw [e]
    unfold Y
    rw [inBasis_mul,funext r]
  have st : Yᴴ = Y := inBasis_star _ _
  refine ⟨Y * Xᴴ,partial_norm _ ?_,?_⟩
  · have h : (Y * Xᴴ) * (Y * Xᴴ)ᴴ = inBasis V (fun i => s i * b i) := by
      rw [conjTranspose_mul,conjTranspose_conjTranspose,st,← Matrix.mul_assoc,Matrix.mul_assoc Y,
        g]
      exact inBasis_mul _ _ _
    rw [h,inBasis_mul]
    congr 1
    funext i
    by_cases z : s i = 0
    · simp [z]
    · simp [b,z]
  · have tr : (X * (Y * Xᴴ)).trace = (Y * (Xᴴ * X)).trace := by
      rw [trace_mul_comm,Matrix.mul_assoc]
    rw [nuclear,tr,g,f]

end
end SignalRead
