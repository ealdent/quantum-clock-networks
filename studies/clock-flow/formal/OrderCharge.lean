import ClockFlow.OrderStack

/-! A record label can compensate a charge change. The charges
on the system need not commute with one another. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}
variable {E : D → Operator I} {C : D → L → Operator I} {p : L}
  {V : Operator (I × L)}

def preserves (E : D → Operator I) (C : D → L → Operator I) (K : L → Operator I) :=
  ∀ i l, C i l * K l=K l * E i

def legal (C : D → L → Operator I) (V : Operator (I × L)) :=
  V ∈ unitary (Operator (I × L)) ∧ ∀ i, Commute V (blockDiagonal (C i))

omit [DecidableEq I] in
theorem stack_charge (i : D) :
    blockDiagonal (C i) * stack K=stack K * E i ↔
      ∀ l, C i l * K l=K l * E i := by
  rw [blocks,stack_product]
  constructor
  · intro h
    exact congrFun (congrArg takeRow h)
  exact fun h => congrArg stack (funext h)

omit [Fintype I] [DecidableEq I] [Fintype L] in
theorem charge_herm (h : ∀ l, (T l).IsHermitian) :
    (blockDiagonal T).IsHermitian := by
  rw [IsHermitian,blockDiagonal_conjTranspose]
  exact congrArg blockDiagonal (funext fun l => (h l).eq)

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem preserves.branch (k : preserves E C K) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ i l, (C i l).IsHermitian) (i : D) (l : L) :
    Commute ((K l)ᴴ*K l) (E i) := gram_central (h i) (c i l) (k i l)

omit [DecidableEq I] [DecidableEq L] in
theorem preserves.total (k : preserves E C K) (h : ∀ i, (E i).IsHermitian)
    (c : ∀ i l, (C i l).IsHermitian) (i : D) :
    Commute (gram K) (E i) :=
  Commute.sum_left _ _ _ (fun l _ => k.branch h c i l)

theorem same_charge (k : preserves E C K) (t : preserves E C T)
    (h : ∀ i, (E i).IsHermitian) (c : ∀ i l, (C i l).IsHermitian)
    (e : gram K=gram T) :
    ∃ V, legal C V ∧ V*stack K=stack T := by
  obtain ⟨V,v,z,m⟩ := extend (fun i => charge_herm (c i)) h
    (fun i => (stack_charge i).mpr (k i)) (fun i => (stack_charge i).mpr (t i))
    (by rw [stack_gram,stack_gram,e])
  exact ⟨_,⟨v,z⟩,m⟩

end ClockFlow.Order
