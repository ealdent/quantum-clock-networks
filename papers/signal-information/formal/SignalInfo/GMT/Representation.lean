import SignalInfo.GMT.Blocks
import SignalInfo.GMT.Gibbs

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {X : CMat (Fin n × E)}

/-- Sum the factored diagonal blocks before taking the entropy. -/
theorem factorMix {F : Type} [Fintype F] [DecidableEq F]
    (A : Matrix F (Fin n × E) ℂ) (p : Fin n → ℝ) (R : Ensemble n F)
    (states : ∀ i, p i • R.state i = (A * J (E := E) i) * (A * J (E := E) i)ᴴ) :
    R.mix p = A * Aᴴ := by
  calc
    _ = ∑ i, A * (J i * (J (E := E) i)ᴴ) * Aᴴ := by
      refine sum_congr rfl fun i _ => ?_
      change (p i : ℂ) • R.state i = _
      rw [Complex.coe_smul,states,← Matrix.mul_assoc,Matrix.mul_assoc _ (J i)ᴴ,
        ← conjTranspose_mul]
    _ = _ := by rw [← Matrix.sum_mul,← Matrix.mul_sum,resolution,Matrix.mul_one]

/-- Appendix A, block representation for any finite rectangular factor of
a positive semidefinite density. Each diagonal block has positive trace,
but the block, the factor and the whole density may be singular. -/
theorem representFactor {F : Type} [Fintype F] [DecidableEq F]
    (a : X.PosSemidef) (tr : X.trace = 1) (pos : ∀ i, 0 < (blk X i i).trace.re)
    (A : Matrix F (Fin n × E) ℂ) (e : X = Aᴴ * A) :
    ∃ (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (R : Ensemble n F) (Q : Ensemble n E),
      (∑ i, p i = 1) ∧ (∀ i, (blk X i i).trace.re = p i) ∧
      (∀ i, blk X i i = p i • Q.state i) ∧
      (∀ i, p i • R.state i = (A * J (E := E) i) * (A * J (E := E) i)ᴴ) ∧ R.mix p = A * Aᴴ ∧
      R.chi hp = vNEntropy a.isHermitian - ∑ i, p i * vNEntropy (Q.ps i).isHermitian ∧
      ∀ i j, nuclear (blk X i j) = Real.sqrt (p i * p j) * fidelities R i j := by
  let p i := (blk X i i).trace.re
  have hp (i : Fin n) : 0 < p i := pos i
  have sp : ∑ i, p i = 1 := by
    have h := congrArg Complex.re tr
    simpa only [p,blk,of_apply,Matrix.trace,diag_apply,Fintype.sum_prod_type,Complex.re_sum,
      Complex.one_re] using h
  let Y (i : Fin n) : Matrix F E ℂ := (Real.sqrt (p i))⁻¹ • (A * J i)
  have f (i : Fin n) : A * J i = Real.sqrt (p i) • Y i :=
    (smul_inv_smul₀ (Real.sqrt_pos.mpr (hp i)).ne' _).symm
  have cross (i j : Fin n) : blk X i j = Real.sqrt (p i * p j) • ((Y i)ᴴ * Y j) := by
    rw [← compress,e,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,f i,f j,
      conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.sqrt_mul (hp i).le]
  have diag (i : Fin n) : blk X i i = p i • ((Y i)ᴴ * Y i) := by
    rw [cross,Real.sqrt_mul_self (hp i).le]
  have qt (i : Fin n) : ((Y i)ᴴ * Y i).trace = 1 := by
    have b : (blk X i i).PosSemidef := by
      rw [← compress]
      exact a.conjTranspose_mul_mul_same _
    have h : (blk X i i).trace = (p i : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp b.trace_nonneg).2.symm
    rw [diag,trace_smul,Complex.real_smul] at h
    exact mul_left_cancel₀ (by exact_mod_cast (hp i).ne' : (p i : ℂ) ≠ 0)
      (h.trans (mul_one _).symm)
  let Q : Ensemble n E := ⟨fun i => (Y i)ᴴ * Y i,
    fun i => posSemidef_conjTranspose_mul_self _,qt⟩
  let R : Ensemble n F := ⟨fun i => Y i * (Y i)ᴴ,
    fun i => posSemidef_mul_conjTranspose_self' _,fun i => (trace_mul_comm _ _).trans (qt i)⟩
  have states (i : Fin n) : p i • R.state i = (A * J (E := E) i) * (A * J (E := E) i)ᴴ := by
    conv_rhs => rw [f i,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Real.mul_self_sqrt (hp i).le]
  have mix := factorMix A p R states
  refine ⟨p,hp,R,Q,sp,fun _ => rfl,diag,states,mix,?_,?_⟩
  · have h : vNEntropy (R.mix_pos hp).isHermitian = vNEntropy a.isHermitian :=
      (congr_entropy mix _ _).trans ((vNEntropy_mul_conjTranspose_eq A).trans
        (congr_entropy e.symm _ _))
    rw [Ensemble.chi,h]
    exact congrArg (_ - ·) (sum_congr rfl fun i _ =>
      congrArg (p i * ·) (vNEntropy_mul_conjTranspose_eq (Y i)))
  · intro i j
    rw [cross,normScale (Real.sqrt_nonneg _),crossNormAny]
    rfl

/-- Every block density with positive block traces admits such a realization.
A square factor suffices when no specific factor is prescribed. -/
theorem represent (a : X.PosSemidef) (tr : X.trace = 1)
    (pos : ∀ i, 0 < (blk X i i).trace.re) :
    ∃ (p : Fin n → ℝ) (hp : ∀ i, 0 < p i) (R : Ensemble n (Fin n × E)) (Q : Ensemble n E),
      (∑ i, p i = 1) ∧ (∀ i, (blk X i i).trace.re = p i) ∧
      (∀ i, blk X i i = p i • Q.state i) ∧
      R.chi hp = vNEntropy a.isHermitian - ∑ i, p i * vNEntropy (Q.ps i).isHermitian ∧
      ∀ i j, nuclear (blk X i j) = Real.sqrt (p i * p j) * fidelities R i j := by
  obtain ⟨A,e⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp a.nonneg
  obtain ⟨p,hp,R,Q,sp,d,diag,_,_,chi,cross⟩ := representFactor a tr pos A e
  exact ⟨p,hp,R,Q,sp,d,diag,chi,cross⟩

/-- Conversely the unrotated square roots of an arbitrary ensemble give a
block density with the prescribed diagonal blocks and both identities. -/
theorem canonicalFactor (R : Ensemble n E) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (sp : ∑ i, p i = 1) :
    ∃ A : Matrix E (Fin n × E) ℂ,
      (∀ i, A * J (E := E) i = Real.sqrt (p i) • CFC.sqrt (R.state i)) ∧
      (Aᴴ * A).trace = 1 ∧ R.mix p = A * Aᴴ ∧
      (∀ i, blk (Aᴴ * A) i i = p i • R.state i) ∧
      R.chi hp = vNEntropy (posSemidef_conjTranspose_mul_self A).isHermitian -
        ∑ i, p i * vNEntropy (R.ps i).isHermitian ∧
      ∀ i j, nuclear (blk (Aᴴ * A) i j) = Real.sqrt (p i * p j) * fidelities R i j := by
  let A : Matrix E (Fin n × E) ℂ :=
    Matrix.of fun b z => Real.sqrt (p z.1) • CFC.sqrt (R.state z.1) b z.2
  have col (i : Fin n) : A * J (E := E) i = Real.sqrt (p i) • CFC.sqrt (R.state i) := by
    ext a b
    simp [A,J,Matrix.mul_apply]
  have block (i j : Fin n) : blk (Aᴴ * A) i j =
      Real.sqrt (p i * p j) • (CFC.sqrt (R.state i) * CFC.sqrt (R.state j)) := by
    rw [← compress,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc,col,col,
      conjTranspose_smul,star_trivial,R.adj,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.sqrt_mul (hp i).le]
  have mix : R.mix p = A * Aᴴ := by
    apply factorMix
    intro i
    rw [col,conjTranspose_smul,star_trivial,R.adj,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.mul_self_sqrt (hp i).le,R.sq]
  refine ⟨A,col,?_,mix,?_,?_,?_⟩
  · rw [trace_mul_comm,← mix,Ensemble.mix,trace_sum]
    simp [trace_smul,R.tr,← Complex.ofReal_sum,sp]
  · intro i
    rw [block,Real.sqrt_mul_self (hp i).le,R.sq]
  · unfold Ensemble.chi
    exact congrArg (· - _) ((congr_entropy mix _ _).trans (vNEntropy_mul_conjTranspose_eq A))
  · intro i j
    rw [block,normScale (Real.sqrt_nonneg _)]
    rfl

end SignalRead.GMT
