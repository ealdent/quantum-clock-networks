import Frontiers.path_capacity.extensions.OrbitBlocks

/-! A pure orbit contributes one rank-one block per occupied energy even when eigenspaces have multiplicities. -/
namespace PathClock.Clock
open Real Matrix Finset SignalInfo SignalRead PathMoments MeasureTheory
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} (C : Clock d)

def columns : Matrix (Fin d) C.active ℂ :=
  Matrix.of fun i e => if C.energy i = e.val then (√(C.p i):ℂ) else 0

theorem bands : C.columnsᴴ * C.columns = diagonal fun e => (C.mass e : ℂ) := by
  ext e f
  rw [Matrix.mul_apply]
  by_cases h : e = f
  · subst f
    rw [diagonal_apply_eq,mass,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    by_cases m : C.energy i = e.val
    · simp only [conjTranspose_apply,columns,Matrix.of_apply,m,if_true,Complex.star_def,
        Complex.conj_ofReal,← sq,← Complex.ofReal_pow,Real.sq_sqrt (C.pos i)]
    simp [columns,m]
  rw [diagonal_apply_ne _ h]
  apply sum_eq_zero
  intro i _
  by_cases m : C.energy i = e.val
  · have n : C.energy i ≠ f.val := fun t => h (Subtype.ext (m.symm.trans t))
    simp [columns,n]
  simp [columns,m]

variable (μ : Measure Interval) [IsProbabilityMeasure μ]

theorem factor (h : C.quiet (C.source.average μ)) :
    C.source.average μ = C.columns * C.columnsᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases b : C.energy i = C.energy j
  · rw [C.average_cell,b,sub_self]
    rcases (C.pos j).eq_or_lt with z|z
    · simp [columns,← z]
    let e : C.active := ⟨C.energy j,C.occupied z⟩
    rw [sum_eq_single_of_mem e (mem_univ _)]
    · simp [columns,e,b,wave]
    intro f _ n
    have m : C.energy j ≠ f.val := fun t => n (Subtype.ext t.symm)
    simp [columns,m]
  rw [h i j b]
  symm
  apply sum_eq_zero
  intro e _
  by_cases m : C.energy j = e.val
  · have n : C.energy i ≠ e.val := fun t => b (t.trans m.symm)
    simp [columns,n]
  simp [columns,m]

theorem classical_value [NeZero d] (h : C.quiet (C.source.average μ)) :
    C.source.information μ = ∑ e, negMulLog (C.mass e) := by
  rw [Source.information]
  simp only [C.pure,integral_zero,sub_zero]
  refine (SignalLab.congr_entropy (C.factor μ h) _ _).trans
    ((vNEntropy_mul_conjTranspose_eq C.columns).trans ?_)
  rw [vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) C.mass (by simpa using C.bands)]
  simp only [negMulLog_def,neg_mul,sum_neg_distrib]

end
end PathClock.Clock
