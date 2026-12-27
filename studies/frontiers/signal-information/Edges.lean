import Frontiers.signal_information.extensions.Signals

/-! Pull each polar witness into the eigenbases belonging to its two
endpoints. A single global alignment of purifications is unnecessary. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {n : ℕ}

theorem frame_norm (U : Frame E) : ‖U.val‖ = 1 :=
  CStarRing.norm_of_mem_unitary U.property

theorem move (U V : Frame E) (B : CMat E) (h : ‖B‖ ≤ 1) :
    ‖V.valᴴ * B * U.val‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [frame_norm,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [l2_opNorm_conjTranspose,frame_norm,one_mul]
  exact h

omit [Nonempty E] in
theorem return_trace (U V : Frame E) (X B : CMat E) :
    ((U.valᴴ * X * V.val) * (V.valᴴ * B * U.val)).trace = (X*B).trace := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V.val V.valᴴ,
    right,Matrix.mul_one,trace_mul_cycle,← Matrix.mul_assoc,
    right, Matrix.one_mul]

omit [Nonempty E] [DecidableEq E] in
theorem reverse_trace {Γ : CMat (Fin n × E)} (ps : Γ.PosSemidef)
    (i j : Fin n) (A : CMat E) :
    (blk Γ i j * Aᴴ).trace.re = (blk Γ j i * A).trace.re := by
  have h : blk Γ i j = (blk Γ j i)ᴴ := by
    ext a b
    exact (ps.isHermitian.apply (i,a) (j,b)).symm
  rw [h, ← conjTranspose_mul,trace_conjTranspose,Complex.star_def,Complex.conj_re,trace_mul_comm]

namespace Ensemble
variable (R : Ensemble n E) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
include hp

theorem align (i j : Fin n) :
    ∃ B : CMat E, ‖B‖ ≤ 1 ∧
      (blk (R.density p) i j * B).trace.re =
        Real.sqrt (p i*p j) * root (R.state i) (R.state j) := by
  let X := CFC.sqrt (R.state i) * CFC.sqrt (R.state j)
  obtain ⟨B,h,b⟩ := polar X
  have f : (R.amp i)ᴴ * R.amp j = (R.basis i).valᴴ * X * (R.basis j).val := by
    simp only [amp,X,conjTranspose_mul,adj,Matrix.mul_assoc]
  refine ⟨_,move (R.basis i) (R.basis j) B h,?_⟩
  rw [inter R hp,f,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul,return_trace,b]
  rfl

theorem all_edges {c : Fin n → Fin n → ℝ} (sym : ∀ i j, c i j = c j i)
    (lower : ∀ i j, i ≠ j → c i j ≤ root (R.state i) (R.state j)) :
    ∃ U : Blocks (Fin n) E, (∀ i, U i i = 1) ∧ (∀ i j, U j i = (U i j)ᴴ) ∧
      (∀ i j, i ≠ j → ‖U i j‖ ≤ 1) ∧
      (∀ i j, i ≠ j → Real.sqrt (p i*p j) * c i j ≤
        (blk (R.density p) i j * U j i).trace.re) := by
  choose B h e using R.align hp
  let U : Blocks (Fin n) E :=
    Matrix.of fun i j => if i = j then 1 else if j < i then B j i else (B i j)ᴴ
  have z (i j : Fin n) (l : i < j) : U j i = B i j ∧ U i j = (B i j)ᴴ := by
    simp [U,l.ne,l.ne',l,l.not_gt]
  refine ⟨U,by intro i; simp [U],?_,?_,?_⟩
  · intro i j
    rcases lt_trichotomy i j with a | a | a
    · rw [(z i j a).1,(z i j a).2,conjTranspose_conjTranspose]
    · simp [a,U]
    · rw [(z j i a).2,(z j i a).1]
  · intro i j ne
    rcases ne.lt_or_gt with a|a
    · rw [(z i j a).2,l2_opNorm_conjTranspose]
      exact h i j
    · rw [(z j i a).1]
      exact h j i
  · intro i j ne
    rcases ne.lt_or_gt with a|a
    · rw [(z i j a).1,e]
      exact mul_le_mul_of_nonneg_left (lower i j ne) (Real.sqrt_nonneg _)
    · rw [(z j i a).2,reverse_trace (R.density_pos _),e,sym i j,mul_comm (p i)]
      exact mul_le_mul_of_nonneg_left (lower j i ne.symm) (Real.sqrt_nonneg _)

theorem mixed_bound (sp : ∑ i, p i = 1) {c : Fin n → Fin n → ℝ}
    (sym : ∀ i j, c i j = c j i)
    (lower : ∀ i j, i ≠ j → c i j ≤ root (R.state i) (R.state j))
    {K : RMat (Fin n)} (k : K.IsHermitian) (sign : ∀ i j, i ≠ j → 0 ≤ K i j)
    (Z : 0 < (NormedSpace.exp ℝ K).trace) :
    R.chi hp ≤ cert p c K := by
  obtain ⟨U,one,adj,small,b⟩ := R.all_edges hp sym lower
  rw [split R hp]
  exact block_bound (R.density_pos p) (R.mass hp sp) R.weights R.wt R.normalized
    (R.diagonal hp) k sign Z one adj small b

end Ensemble
end
end SignalRead
