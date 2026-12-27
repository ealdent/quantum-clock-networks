import Frontiers.signal_information.extensions.GibbsBound
import Frontiers.curve_information.Domination
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Compare block exponentials with the scalar weighted graph. -/
namespace SignalRead
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section

variable {E N : Type} [Fintype E] [DecidableEq E] [Nonempty E]

omit [Nonempty E] in
theorem entry (B : CMat E) (i j : E) : ‖B i j‖ ≤ ‖B‖ := by
  have h := B.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  have c := (PiLp.norm_apply_le _ i).trans h
  rw [EuclideanSpace.norm_single,norm_one,mul_one] at c
  have q : ((EuclideanSpace.equiv E ℂ).symm (B *ᵥ (EuclideanSpace.single j 1))) i = B i j := by
    change (B *ᵥ (EuclideanSpace.single j 1)) i = _
    simp [mulVec,dotProduct,EuclideanSpace.single_apply]
  rwa [q] at c

abbrev Blocks (N E : Type) := Matrix N N (CMat E)

def flat (T : Blocks N E) := Matrix.comp N N E E ℂ T

def blk (A : CMat (N × E)) (i j : N) : CMat E := Matrix.of fun a b => A (i,a) (j,b)

variable [Fintype N] [DecidableEq N]

omit [Nonempty E] in
theorem flat_exp (T : Blocks N E) : exp ℝ (flat T) = flat (exp ℝ T) := by
  have h : Continuous (Matrix.compRingEquiv N E ℂ : Blocks N E → CMat (N × E)) := by
    change Continuous ((compAlgEquiv N E ℂ ℂ).toLinearEquiv : Blocks N E → CMat (N × E))
    exact ((compAlgEquiv N E ℂ ℂ).toLinearEquiv).continuous_of_finiteDimensional
  exact (map_exp ℝ (Matrix.compRingEquiv N E ℂ) h T).symm

theorem diagonal_bound (T : Blocks N E) (K : RMat N)
    (h : ∀ i j, ‖T i j‖ ≤ K i j)
    (i : N) (a : E) : (exp ℝ (flat T) (i,a) (i,a)).re ≤ exp ℝ K i i := by
  rw [flat_exp]
  have d := InformationGraph.domination T K h i i
  exact (Complex.re_le_norm _).trans ((entry _ a a).trans d)

theorem translated {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (T : A) (t : ℝ) : exp ℝ (T + t • (1:A)) = Real.exp t • exp ℝ T := by
  have h : Commute T (t • (1:A)) := (Commute.one_right T).smul_right t
  have e := map_exp ℝ (algebraMap ℝ A) (continuous_algebraMap ℝ A) t
  rw [exp_add_of_commute h,← Algebra.algebraMap_eq_smul_one,← e,
    ← Real.exp_eq_exp_ℝ,Algebra.algebraMap_eq_smul_one,Algebra.mul_smul_comm,
    mul_one]

theorem normed_shift (T : Blocks N E) (K : RMat N)
    (same : ∀ i, T i i = K i i • (1 : CMat E))
    (off : ∀ i j, i ≠ j → ‖T i j‖ ≤ K i j) :
    ∀ i a, (exp ℝ (flat T) (i,a) (i,a)).re ≤ exp ℝ K i i := by
  let r := ∑ i, |K i i|
  let H : Blocks N E := T + r • 1
  let L : RMat N := K + r • 1
  have b (i j : N) : ‖H i j‖ ≤ L i j := by
    by_cases ne : i = j
    · subst j
      have pos : 0 ≤ K i i + r := by
        have t : |K i i| ≤ r := single_le_sum (f := fun j => |K j j|)
          (fun _ _ => abs_nonneg _) (mem_univ i)
        linarith [neg_le_abs (K i i)]
      simp only [H,L,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,same,
        ← add_smul,mul_one,smul_eq_mul]
      rw [← Complex.coe_smul, Matrix.cstar_norm_def,map_smul,norm_smul,
        Complex.norm_real,Real.norm_of_nonneg pos,map_one,norm_one,mul_one]
    · simpa [H,L,Matrix.one_apply,ne] using off i j ne
  have ef : flat H = flat T + r • 1 := map_add (compAlgEquiv N E ℂ ℝ) T (r • 1) |>.trans
    (by rw [map_smul,map_one];rfl)
  intro i a
  have d := diagonal_bound H L b i a
  rw [ef,translated,Matrix.smul_apply,Complex.smul_re] at d
  unfold L at d
  rw [translated,Matrix.smul_apply,smul_eq_mul,smul_eq_mul] at d
  exact le_of_mul_le_mul_left d (Real.exp_pos r)

end
end SignalRead
