import ClockFlow.RepeatSupport

/-! Matrix elements of circuits with a fixed number of occurrences of
a proposed operation. Multiplication connects wires, addition coherently
sums paths. No normalization is required for the algebraic implication. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

abbrev Expression (I : Type*) := Operator I → Operator I

inductive uses (H : D → Operator I) : ℕ → Expression I → Prop where
  | part {A} (a : A ∈ symmetries H) : uses H 0 (fun _ => A)
  | box : uses H 1 id
  | together {m n f g} (a : uses H m f) (b : uses H n g) :
      uses H (m+n) (fun X => f X * g X)
  | sum {m f g} (a : uses H m f) (b : uses H m g) :
      uses H m (fun X => f X + g X)

variable {n m : ℕ} {f g : Expression I}

theorem uses.here (a : uses H n f) (u : U ∈ symmetries H) : f U ∈ symmetries H := by
  induction a with
  | part k => exact k
  | box => exact u
  | together _ _ i j => exact here_mul i j
  | sum _ _ i j => exact (symmetries H).add_mem i j

theorem uses.product (a : uses H n f) (k : A ∈ symmetries H) :
    uses H n (fun X => A*f X) := by
  simpa only [zero_add] using (uses.part k).together a

theorem uses.coefficient (a : uses H n f) (z : ℂ) :
    uses H n (fun X => z • f X) := by
  simpa only [Matrix.smul_mul,Matrix.one_mul] using a.product
    ((symmetries H).smul_mem z (here_one H))

theorem uses.finite {L : Type*} (t : Finset L) (F : L → Expression I)
    (a : ∀ l, uses H n (F l)) : uses H n (fun X => ∑ l ∈ t, F l X) := by
  classical
  have b (m : ℕ) : ∃ f, uses H m f := by
    induction m with
    | zero => exact ⟨_,uses.part (here_one H)⟩
    | succ m ih =>
      obtain ⟨f,w⟩ := ih
      exact ⟨_,w.together uses.box⟩
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨f,w⟩ := b n
    simpa using w.coefficient 0
  | @insert i t h ih =>
    simp only [sum_insert h]
    exact (a i).sum ih

end ClockFlow.Repeat
