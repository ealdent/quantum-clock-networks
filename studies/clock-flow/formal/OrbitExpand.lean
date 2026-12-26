import ClockFlow.OrbitCommute

/-! Act with a basis of the invariant matrices on all columns.
This enlarges the comparison to include every cross term. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
variable {Z : Type*} [Fintype Z] (b : Module.Basis Z ℂ (central T))

def expanded (M : Matrix I J ℂ) : Matrix I (Z × J) ℂ :=
  Matrix.of fun i z => ((b z.1).val * M) i z.2

def equalTests (T : Set (Operator I)) (M N : Matrix I J ℂ) :=
  ∀ A ∈ central T, Mᴴ*A*M=Nᴴ*A*N

omit [Fintype Z] [Fintype J] [DecidableEq J] in
theorem expanded_gram (t : selfClosed T) (h : equalTests T M N) :
    (expanded b M)ᴴ*expanded b M=(expanded b N)ᴴ*expanded b N := by
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  have g := h _ (central_mul (central_adj t (b i).property) (b j).property)
  have m : ((b i).val*M)ᴴ*((b j).val*M) = ((b i).val*N)ᴴ*((b j).val*N) := by
    rw [conjTranspose_mul,conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc Mᴴ,Matrix.mul_assoc Nᴴ]
    exact g
  exact congrArg (fun X => X k l) m

omit [Fintype J] [DecidableEq J] in
theorem all_of_basis {A : Operator I} (a : A ∈ central T)
    (h : ∀ z, V*((b z).val*M)=(b z).val*N) : V*(A*M)=A*N := by
  let X : central T := ⟨A,a⟩
  have k : ∑ i, b.repr X i • (b i).val=A := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using congrArg (fun Y : central T => Y.val) (b.sum_repr X)
  rw [← k,Matrix.sum_mul,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,h]

omit [Fintype J] [DecidableEq J] in
theorem send_expanded : V*expanded b M=expanded b N ↔
    ∀ A ∈ central T, V*(A*M)=A*N := by
  constructor
  · intro h _ a
    apply all_of_basis b a
    intro z
    ext i j : 1
    exact congrArg (fun X => X i (z,j)) h
  intro h
  ext i ⟨z,j⟩ : 1
  exact congrArg (fun X => X i j) (h _ (b z).property)

end ClockFlow.Conserving
