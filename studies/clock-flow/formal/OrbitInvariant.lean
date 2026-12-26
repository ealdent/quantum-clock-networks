import ClockFlow.OrbitTheorem
import ClockFlow.LinearMove

/-! Only linear tests fixed by every candidate occur. A basis of the
space of such tests, or its Hermitian members, suffices. -/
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

theorem invariant_iff [Nonempty I] : A ∈ central (options D H : Set (Operator I)) ↔
    ∀ U, allowed H U → selectable D (channel U) → channel U A=A := by
  have t : (¬ moves D H A) ↔ ∀ U, allowed H U → selectable D (channel U) → channel U A=A := by
    constructor
    · exact fun n U a b => by_contra fun e => n ⟨U,a,b,e⟩
    exact fun h ⟨U,a,b,n⟩ => n (h U a b)
  rw [← t,move_test]
  push Not
  exact ⟨fun h _ p => (central_iff.mp h _ p).symm,fun h B p => (h B p).symm⟩

omit [Fintype J] [DecidableEq J] in
theorem equal_basis : equalTests T M N ↔
    ∀ i, Mᴴ*(b i).val*M=Nᴴ*(b i).val*N := by
  refine ⟨fun h i => h _ (b i).property,?_⟩
  intro h A a
  let X : central T := ⟨A,a⟩
  have k : ∑ i, b.repr X i • (b i).val=A := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using
      congrArg (fun Y : central T => Y.val) (b.sum_repr X)
  rw [← k,Matrix.mul_sum,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,h]

omit [Fintype J] [DecidableEq J] in
theorem equal_hermitian (t : selfClosed T) : equalTests T M N ↔
    ∀ A ∈ central T, A.IsHermitian → Mᴴ*A*M=Nᴴ*A*N := by
  refine ⟨fun h _ a _ => h _ a,?_⟩
  intro h A a
  obtain ⟨x,y,k⟩ := cartesian A
  have v := central_adj t a
  have p := h _ ((central T).add_mem a v) x
  have q := h _ ((central T).smul_mem _ ((central T).sub_mem a v)) y
  rw [k,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,p,
    Matrix.mul_smul Mᴴ,Matrix.mul_smul Nᴴ,Matrix.smul_mul,q,Matrix.smul_mul]

end ClockFlow.Conserving
