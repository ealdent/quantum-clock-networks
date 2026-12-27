import ClockFlow.AnswerDisk

/-! Exact joint readability of two attenuated signed questions, even
against arbitrary tables judged only on the two scalar contrasts. -/
noncomputable section
namespace ClockFlow.Answer
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {P F A B H R U W X Y Z : Operator I} {G : L → Operator I} {a b : L → Bool}

omit [Fintype I] in
theorem disk_total (U W : Operator I) (x y : ℝ) :
    ∑ v, disk U W x y v=1 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,disk,mix,sign_true,sign_false]
  module

omit [Fintype I] in
theorem disk_reads (U W : Operator I) (x y : ℝ) :
    read (disk U W x y) Prod.fst=x • U ∧ read (disk U W x y) Prod.snd=y • W := by
  constructor <;>
    simp only [read,Fintype.sum_prod_type,Fintype.sum_bool,disk,mix,sign_true,sign_false] <;> module

theorem disk_parent (u : Symmetry U) (w : Symmetry W)
    (e : U*W= -(W*U)) {x y : ℝ} (d : x^2+y^2≤1) : parent (disk U W x y) :=
  ⟨disk_pos u w e d,disk_total _ _ _ _⟩

theorem disk_necessary [Nonempty I] (g : parent G) (u : Symmetry U)
    (w : Symmetry W) (e : U*W= -(W*U)) {x y : ℝ}
    (r : dot U (read G a)=x * Fintype.card I) (s : dot W (read G b)=y * Fintype.card I) :
    x^2+y^2≤1 := by
  have p := ellipse g u w.herm e a b
  rw [← dot_self w.herm,w.score,r,s] at p
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card I:ℝ)^3 by positivity)
  linarith

theorem disk_iff [Nonempty I] (u : Symmetry U) (w : Symmetry W)
    (e : U*W= -(W*U)) (x y : ℝ) :
    (∃ G : Bool × Bool → Operator I, parent G ∧ read G Prod.fst=x • U ∧
      read G Prod.snd=y • W) ↔ x^2+y^2≤1 := by
  constructor
  · rintro ⟨G,g,r,s⟩
    apply disk_necessary (a:=Prod.fst) (b:=Prod.snd) g u w e
    · rw [r,dot_symm,dot_scale,u.score]
    rw [s,dot_symm,dot_scale,w.score]
  exact fun d => ⟨_,disk_parent u w e d,disk_reads _ _ _ _⟩

end ClockFlow.Answer
