import ClockFlow.PairedReadout

/-! The two signed expectations vanish exactly at the two different
boundaries. Each is nonnegative on independent identical archives. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

theorem outside_pos {u : L → L → ℝ} (p : ∀ i j, 0≤u i j) : 0 ≤ outside u :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> first | exact p _ _ | exact le_rfl

theorem outside_null {u : L → L → ℝ} (p : ∀ i j, 0≤u i j) :
    outside u=0 ↔ ∀ i j, i≠j → u i j=0 := by
  have q (i j : L) : 0 ≤ if i≠j then u i j else 0 := by
    split
    · exact p i j
    exact le_rfl
  rw [outside,sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => q i j)]
  simp only [mem_univ,forall_const]
  constructor
  · intro h i j n
    have v := (sum_eq_zero_iff_of_nonneg (fun j _ => q i j)).mp (h i) j (mem_univ _)
    rwa [if_pos n] at v
  intro h i
  apply sum_eq_zero
  intro j _
  split
  · exact h _ _ (by assumption)
  rfl

theorem disjoint (a : 0 ≤ A) (b : 0 ≤ B) : dot A B=0 ↔ A*B=0 := by
  rw [dot_symm]
  refine ⟨Recall.dot_zero b a,fun h => ?_⟩
  rw [dot_symm,dot,h,trace_zero,Complex.zero_re]

theorem common_pos (K : L → Operator I) (r : 0 ≤ R) : 0 ≤ common K R :=
  outside_pos fun _ _ => Recall.positive_dot (Partition.channel_pos r _) (Partition.channel_pos r _)

omit [DecidableEq I] in
theorem cross_pos (K : L → Operator I) (R : Operator I) : 0 ≤ cross K R :=
  outside_pos fun _ _ => Tag.weight_nonneg _

theorem memory_zero [Nonempty L] (a : Tag.complete K) (r : GroundRelation.density R) :
    common K R=0 ↔ Partition.single K R := by
  have p (i : L) : 0 ≤ Partition.branch K R i := Partition.channel_pos r.1.nonneg _
  rw [Partition.retained_iff a r,common,outside_null
    (fun i j => Recall.positive_dot (p i) (p j))]
  simp only [fun i j => disjoint (p i) (p j)]

omit [DecidableEq I] in
theorem phase_zero (K : L → Operator I) (R : Operator I) :
    cross K R=0 ↔ Partition.diagonal K R := by
  rw [cross,outside_null (fun _ _ => Tag.weight_nonneg _)]
  simp only [Tag.weight_zero,Partition.diagonal]

end ClockFlow.Paired
