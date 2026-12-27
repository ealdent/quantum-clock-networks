import Frontiers.signal_information.extensions.BlockHeat
import Frontiers.signal_information.extensions.Dual

/-! A mixed signal uses a whole internal space at each label.
Only the diagonal data of the Gram blocks enter the reference term.
One independently chosen contraction per undirected edge suffices. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

variable {n : ℕ} {E : Type}
def coupled (K : RMat (Fin n)) (U : Blocks (Fin n) E) : Blocks (Fin n) E :=
  Matrix.of fun i j => K i j • U i j

theorem coupled_hermitian {U : Blocks (Fin n) E} {K : RMat (Fin n)}
    (k : K.IsHermitian) (adj : ∀ i j, U j i = (U i j)ᴴ) :
    (flat (coupled K U)).IsHermitian := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have e : K j i = K i j := by simpa using k.apply i j
  simp only [conjTranspose_apply,flat,comp_apply,coupled,of_apply,Matrix.smul_apply,
    adj j i,star_smul,star_trivial,e]

variable [Fintype E] [DecidableEq E]

theorem scale (a : ℝ) (A : CMat E) : ‖a • A‖ = |a| * ‖A‖ := by
  rw [← Complex.coe_smul,Matrix.cstar_norm_def,map_smul,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,← Matrix.cstar_norm_def]

omit [DecidableEq E] in
theorem trace_blocks (Γ : CMat (Fin n × E)) (T : Blocks (Fin n) E) :
    (Γ * flat T).trace = ∑ i, ∑ j, (blk Γ i j * T j i).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Matrix.mul_apply,
    blk,flat,comp_apply,of_apply]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

variable {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ} {Γ : CMat (Fin n × E)}
  {K : RMat (Fin n)} {U : Blocks (Fin n) E}

theorem payment (diag : ∀ i, (blk Γ i i).trace.re = p i)
    (k : K.IsHermitian) (sign : ∀ i j, i ≠ j → 0 ≤ K i j)
    (one : ∀ i, U i i = 1)
    (lower : ∀ i j, i ≠ j → Real.sqrt (p i*p j) * c i j ≤
      (blk Γ i j * U j i).trace.re) :
    price p c K ≤ (Γ * flat (coupled K U)).trace.re := by
  rw [price,← sum_add_distrib,trace_blocks,Complex.re_sum]
  apply sum_le_sum
  intro i _
  conv_lhs => lhs; rw [← Fintype.sum_ite_eq i (fun j => p i * K i j)]
  rw [← sum_add_distrib,Complex.re_sum]
  apply sum_le_sum
  intro j _
  have e : K j i = K i j := by simpa using k.apply i j
  rw [coupled,of_apply,e,Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [one,diag,mul_comm]
  · rw [if_neg h,if_pos h,zero_add]
    exact mul_le_mul_of_nonneg_left (lower i j h) (sign i j h)

variable [Nonempty E]

theorem partition (q : Fin n → E → ℝ)
    (pos : ∀ i a, 0 ≤ q i a) (mass : ∀ i, ∑ a, q i a = 1)
    (sign : ∀ i j, i ≠ j → 0 ≤ K i j)
    (one : ∀ i, U i i = 1) (small : ∀ i j, i ≠ j → ‖U i j‖ ≤ 1) :
    (∑ z : Fin n × E, q z.1 z.2 * (exp ℝ (flat (coupled K U)) z z).re) ≤
      (exp ℝ K).trace := by
  have h (i j : Fin n) (ne : i ≠ j) : ‖coupled K U i j‖ ≤ K i j := by
    rw [coupled,of_apply,scale,abs_of_nonneg (sign i j ne)]
    exact mul_le_of_le_one_right (sign i j ne) (small i j ne)
  have b := normed_shift (coupled K U) K (by intro i; simp [coupled,one]) h
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  rw [diag_apply]
  refine le_trans (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (b i a) (pos i a))) ?_
  rw [← Finset.sum_mul, mass,one_mul]

/-- Entropy bound on an arbitrary block density, with each internal
basis chosen to diagonalize that label's normalized state. -/
theorem block_bound (ps : Γ.PosSemidef) (tr : Γ.trace = 1)
    (q : Fin n → E → ℝ) (pos : ∀ i a, 0 ≤ q i a) (mass : ∀ i, ∑ a, q i a = 1)
    (diagonal : ∀ i a, Γ (i,a) (i,a) = ((p i*q i a:ℝ):ℂ))
    (k : K.IsHermitian) (sign : ∀ i j, i ≠ j → 0 ≤ K i j)
    (Z : 0 < (exp ℝ K).trace)
    (one : ∀ i, U i i = 1) (adj : ∀ i j, U j i = (U i j)ᴴ)
    (small : ∀ i j, i ≠ j → ‖U i j‖ ≤ 1)
    (lower : ∀ i j, i ≠ j → Real.sqrt (p i*p j) * c i j ≤
      (blk Γ i j * U j i).trace.re) :
    vNEntropy ps.isHermitian + (∑ i, p i * ∑ a, q i a * Real.log (q i a)) ≤ cert p c K := by
  have a (i : Fin n) : (blk Γ i i).trace.re = p i := by
    simp only [Matrix.trace,Matrix.diag_apply,blk,of_apply,Complex.re_sum,diagonal,
      Complex.ofReal_re,← Finset.mul_sum,mass,mul_one]
  have h := gibbs ps tr (coupled_hermitian k adj) (fun z => q z.1 z.2)
    (fun z => pos _ _) (by rintro ⟨i,a⟩ e; simp [diagonal,show q i a = 0 from e])
    Z (partition q pos mass sign one small)
  simp only [Fintype.sum_prod_type,diagonal,Complex.ofReal_re,mul_assoc,← Finset.mul_sum] at h
  exact le_sub_iff_add_le.mpr ((add_le_add (le_refl _) (payment a k sign one lower)).trans h)

end
end SignalRead
