import SignalInfo.GMT.Perron
import SignalInfo.GMT.Gibbs

noncomputable section
namespace SignalRead.GMT
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

variable {U : Blocks (Fin n) E} {B : Fin n → CMat E} {K : RMat (Fin n)}

theorem scalarShift (u : Connection U) (K : RMat (Fin n)) (s : ℝ) :
    flat (coupled (K + s • (1 : RMat (Fin n))) U) =
      flat (coupled K U) + s • (1 : CMat (Fin n × E)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases eq : i = j
  · subst j
    simp [flat,coupled,comp_apply,u.one,add_smul,one_apply]
  · simp [flat,coupled,comp_apply,eq,one_apply]

variable [NeZero n] [Nonempty E]

theorem strictGraph (hyp : GraphBound) (k : K.IsHermitian)
    (off : ∀ i j, i ≠ j → 0 < K i j) (u : Connection U)
    (b : ∀ i, (B i).IsHermitian) (z : ∀ i, Z (B i) = 1) :
    Z (flat (coupled K U) + site B) ≤ (exp ℝ K).trace := by
  obtain ⟨s,x,h,e⟩ := positiveEigenvector k off
  have sym : (K + (-s) • (1 : RMat (Fin n))).IsHermitian :=
    k.add (by simp [IsHermitian])
  have pos : Off (K + (-s) • (1 : RMat (Fin n))) := by
    intro i j ne
    simpa [ne] using (off i j ne).le
  have ker : (K + (-s) • (1 : RMat (Fin n))) *ᵥ x = 0 := by
    rw [add_mulVec,smul_mulVec,one_mulVec,e,neg_smul,add_neg_cancel]
  have q := hyp sym pos ⟨x,h,ker⟩ u b
  rw [scalarShift u,add_right_comm,Z,translated,trace_smul,Complex.smul_re,smul_eq_mul,
    translated] at q
  simp only [z,mul_one,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum] at q
  exact le_of_mul_le_mul_left q (Real.exp_pos _)

open Filter Topology

/-- Add a positive constant to every entry, then use continuity at zero.
This covers disconnected graphs without decomposing the block space. -/
theorem graphToNormalized (hyp : GraphBound) : Normalized := by
  intro n _ E _ _ _ K U B k off u b z
  let A (r : ℝ) : RMat (Fin n) := Matrix.of fun i j => K i j + r
  have sym (r : ℝ) : (A r).IsHermitian := by
    ext i j
    have e : K j i = K i j := by simpa using k.apply i j
    simp [A,e]
  have t : Continuous A := continuous_matrix fun i j => continuous_const.add continuous_id
  have c : Continuous (fun r => flat (coupled (A r) U) + site B) := by
    apply Continuous.add _ continuous_const
    apply continuous_matrix
    rintro ⟨i,a⟩ ⟨j,d⟩
    exact (t.matrix_elem i j).smul continuous_const
  have l : Continuous (fun r => Z (flat (coupled (A r) U) + site B)) :=
    Complex.continuous_re.comp (exp_continuous.comp c).matrix_trace
  have v : Continuous (fun r => (exp ℝ (A r)).trace) := (exp_continuous.comp t).matrix_trace
  have a0 : A 0 = K := by ext i j; simp [A]
  rw [← a0]
  apply le_of_tendsto_of_tendsto'
    ((l.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    ((v.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
  intro m
  exact strictGraph hyp (sym _) (fun i j ne =>
    add_pos_of_nonneg_of_pos (off i j ne) (by positivity)) u b z

end SignalRead.GMT
