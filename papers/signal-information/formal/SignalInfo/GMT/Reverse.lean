import SignalInfo.GMT.Representation

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {Γ : CMat (Fin n × E)}
  {K : RMat (Fin n)} {U : Blocks (Fin n) E}

theorem reversePayment (diag : ∀ i, (blk Γ i i).trace.re = p i)
    (k : K.IsHermitian) (sign : ∀ i j, i ≠ j → 0 ≤ K i j)
    (one : ∀ i, U i i = 1)
    (upper : ∀ i j, i ≠ j → (blk Γ i j * U j i).trace.re ≤
      Real.sqrt (p i*p j) * c i j) :
    (Γ * flat (coupled K U)).trace.re ≤ price p c K := by
  rw [price,← sum_add_distrib,trace_blocks,Complex.re_sum]
  apply sum_le_sum
  intro i _
  conv_rhs => lhs; rw [← Fintype.sum_ite_eq i (fun j => p i * K i j)]
  rw [← sum_add_distrib,Complex.re_sum]
  apply sum_le_sum
  intro j _
  have e : K j i = K i j := by simpa using k.apply i j
  rw [coupled,of_apply,e,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [one,diag,mul_comm]
  · rw [if_neg h,if_pos h,zero_add]
    exact mul_le_mul_of_nonneg_left (upper i j h) (sign i j h)

/-- The site term is bounded for every normalized B, independently
of the conditional blocks of the Gibbs state. -/
theorem entropyToNormalized (hyp : EntropyBound) : Normalized := by
  intro n _ E _ _ _ K U B k off u b z
  have hH := (coupled_hermitian k u.adj).add (siteHermitian b)
  obtain ⟨X,a,tr,g⟩ := attainGibbs hH
  obtain ⟨p,hp,R,Q,sp,d,diag,chi,cross⟩ :=
    represent a.posSemidef tr fun i => (Complex.pos_iff.mp (blockDef a i).trace_pos).1
  have t := reversePayment (Γ := X) (c := fidelities R) d k off u.one
    (fun i j _ => (dual_norm _ _ (frame_norm (⟨_,u.unit j i⟩ : Frame E)).le).trans_eq (cross i j))
  have s : (X * site B).trace.re ≤ -(∑ i, p i * vNEntropy (Q.ps i).isHermitian) := by
    rw [traceSite,← sum_neg_distrib]
    apply sum_le_sum
    intro i _
    have e := upperGibbs (Q.ps i) (Q.tr i) (b i)
    rw [z,Real.log_one] at e
    rw [diag,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (hp i).le
  have ent := hyp R hp sp k off
  rw [chi,cert] at ent
  have pos : 0 < (exp ℝ K).trace := (Zpos (toComplex_isHermitian k)).trans_eq (realZ K)
  apply (Real.log_le_log_iff (Zpos hH) pos).mp
  rw [g,Matrix.mul_add,trace_add,Complex.add_re]
  linarith

end SignalRead.GMT
