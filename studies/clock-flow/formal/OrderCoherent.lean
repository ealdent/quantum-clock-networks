import ClockFlow.OrderCases

/-! Keep the first pointer coherent, append the second in its ready
state and apply one controlled unitary. No intermediate readout is needed. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D S T A B : Type*} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {K : S → T → A → B → Operator I}
  {C : S → T → A → D → B → Operator I} {E : D → Operator I}
  {p : B} {q : A}
variable {V : Operator (I × A)} {W : A → Operator (I × B)}

def append (p : B) (M : Matrix (I × A) I ℂ) : Matrix ((I × B) × A) I ℂ :=
  Matrix.of fun x j => if x.1.2=p then M (x.1.1,x.2) j else 0

def coherent (q : A) (p : B) (V : Operator (I × A)) (W : A → Operator (I × B)) :=
  blockDiagonal W * append p (V*stack (ready q 1))

theorem control (w : ∀ a, W a ∈ unitary (Operator (I × B))) :
    blockDiagonal W ∈ unitary (Operator ((I × B) × A)) := by
  have e : (blockDiagonal W)ᴴ*blockDiagonal W=1 := by
    rw [blockDiagonal_conjTranspose,← blockDiagonal_mul,← blockDiagonal_one]
    exact congrArg blockDiagonal (funext fun a => before (w a))
  exact unitary.mem_iff.mpr ⟨e,Matrix.mul_eq_one_comm.mp e⟩

theorem feedback {C : A → D → B → Operator I}
    (w : ∀ a, legal (C a) (W a)) (i : D) :
    Commute (blockDiagonal W) (blockDiagonal fun a => blockDiagonal (C a i)) :=
  menu_commute fun a => (w a).2 i

omit [DecidableEq I] [DecidableEq A] in
theorem insert_isometry (p : B) (M : Matrix (I × A) I ℂ) :
    (append p M)ᴴ * append p M=Mᴴ*M := by
  ext i j : 1
  simp [Matrix.mul_apply,Fintype.sum_prod_type,append,apply_ite star,ite_mul]

theorem coherent_row (q : A) (p : B) (V : Operator (I × A)) (W : A → Operator (I × B))
    (a : A) (b : B) (i j : I) :
    coherent q p V W ((i,b),a) j=(branches p (W a) b * branches q V a) i j := by
  have m := act p (W a) (branches q V a)
  change _=stack (fun l => branches p (W a) l * branches q V a) (i,b) j
  rw [← m,coherent]
  have r (x : I × B) : stack (ready p (branches q V a)) x j =
      if x.2=p then (V*stack (ready q (1:Operator I))) (x.1,a) j else 0 := by
    by_cases t : x.2=p <;> simp [stack,ready,t,branches,takeRow]
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp [blockDiagonal_apply,append,ite_mul,r]

end ClockFlow.Order
