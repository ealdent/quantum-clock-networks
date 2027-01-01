import ClockFlow.RecallContrast

/-! An individual branch with missed mass e costs at most
(e+√(e(4s−3e)))/2 in one-sided test probability. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

def rebuild (G S : Operator I) := channel (CFC.sqrt G) S
def missed (S G : Operator I) := mass S-dot S G
def penalty (s e : ℝ) := (e+Real.sqrt e*Real.sqrt (4*s-3*e))/2

theorem loss_limits (s : 0 ≤ S) (g : effect F) :
    0 ≤ missed S F ∧ missed S F ≤ mass S :=
  ⟨sub_nonneg.mpr (mass_bound s g),sub_le_self _ (positive_dot s g.1)⟩

theorem recovered (s : 0 ≤ S) (F : Operator I) : 0 ≤ rebuild F S :=
  nonneg_iff_posSemidef.mpr ((nonneg_iff_posSemidef.mp s).mul_mul_conjTranspose_same _)

theorem recovered_mass (S : Operator I) (f : 0 ≤ F) : mass (rebuild F S)=dot S F := by
  rw [mass,rebuild,channel,(root_herm F).eq,trace_mul_cycle,root_self f,trace_mul_comm,dot]

theorem squared_error (s : 0 ≤ S) (g : effect F) (a : effect A) :
    (2*(dot S A-dot (rebuild F S) A)-missed S F)^2 ≤
      missed S F * (4*mass S-3*missed S F) := by
  let M := CFC.sqrt S
  let N := CFC.sqrt F*M
  have x : M*Mᴴ=S := factor s
  have y : N*Nᴴ=rebuild F S := by
    rw [rebuild,channel,← x]
    simp only [N,conjTranspose_mul,Matrix.mul_assoc]
  have v : weight M=mass S := by rw [weight,trace_mul_comm,x,mass]
  have w : weight N=dot S F := by
    rw [weight,trace_mul_comm,y,← recovered_mass S g.1,mass]
  have k : dot S F ≤ pairing M N := by
    apply (dot_mono s (root_bound g)).trans_eq
    rw [← x,evaluate]
  have d := sign_bound a M N
  rw [x,y,v,w] at d
  unfold missed
  nlinarith [sq_le_sq₀ (positive_dot s g.1) ((positive_dot s g.1).trans k) |>.mpr k]

theorem one_side (s : 0 ≤ S) (g : effect F) (a : effect A) :
    dot S A-dot (rebuild F S) A ≤ penalty (mass S) (missed S F) := by
  have k := Real.le_sqrt_of_sq_le (squared_error s g a)
  rw [Real.sqrt_mul (loss_limits s g).1] at k
  unfold penalty
  linarith

end ClockFlow.Recall
