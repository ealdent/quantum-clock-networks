import ClockFlow.MixBlend
import ClockFlow.StaticPhase

/-! If m matrices cover the entire orbit to entrywise
error ε, each off-diagonal entry has size at most m ε, in every
reachable basis. Diagonal entries in one block differ by at most 2m ε. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
open RelativeCode
variable {C : Kit I} {i j : I} {A U : Local I}

variable {S : Type*} [Fintype S] {M : S → Local I} {ε : ℝ}

def covered (C : Kit I) (A : Local I) (M : S → Local I) (ε : ℝ) :=
  ∀ U, Made C U → ∃ s, ∀ i j, ‖(U*A*Uᴴ) i j - M s i j‖ ≤ ε

omit [Fintype S] in
theorem covered.change (h : covered C A M ε) (v : Made C U) :
    covered C (U*A*Uᴴ) M ε := by
  intro V w
  simpa only [Matrix.mul_assoc,conjTranspose_mul] using h _ (w.mul v)

theorem covered.small (h : covered C A M ε) (n : i≠j) :
    ‖A i j‖ ≤ Fintype.card S * ε := by
  apply Static.finite_orbit _ (fun s => M s i j)
  intro x
  have a : Complex.normSq (Static.phase x) = 1 := by
    rw [Complex.normSq_eq_norm_sq,Static.phase,Complex.norm_exp_ofReal_mul_I,one_pow]
  obtain ⟨s,b⟩ := h _ (.phase i a)
  refine ⟨s,?_⟩
  have u := b i j
  rw [mask_adj,mask,mask,mul_diagonal,diagonal_mul,if_neg n.symm,if_pos rfl,
    mul_one,mul_comm (Static.phase x)] at u
  exact u

theorem read_difference (n : i≠j) (A : Local I) :
    let B := balancedGate i j * A * (balancedGate i j)ᴴ
    A i i-A j j=B i j+B j i := by
  have f (a : I) : (A*(balancedGate i j)ᴴ) a i = root*A a i + root*A a j := by
    have h := congrArg star (top_row i j a Aᴴ)
    rw [← conjTranspose_apply,conjTranspose_mul,conjTranspose_conjTranspose] at h
    simpa [root_real] using h
  have g (a : I) : (A*(balancedGate i j)ᴴ) a j = root*A a i - root*A a j := by
    have h := congrArg star (next_row n a Aᴴ)
    rw [← conjTranspose_apply,conjTranspose_mul,conjTranspose_conjTranspose] at h
    simpa [root_real] using h
  dsimp only
  rw [Matrix.mul_assoc,top_row,next_row n,g,g,f,f]
  linear_combination 2*(A j j-A i i)*root_sq

theorem covered.close (h : covered C A M ε) (n : i≠j) (p : link C i j) :
    ‖A i i-A j j‖ ≤ 2*(Fintype.card S * ε) := by
  have d := h.change (blend n p)
  rw [read_difference n,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (d.small n) (d.small n.symm))

end ClockFlow.Mixing
