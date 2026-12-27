import ClockFlow.PairedCalibration

/-! A one-question fit at one source fixes the branch amplitudes on
its entire occupied space. There is no full rank assumption. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def restrict (K : L → Operator I) (P : Operator I) (l : L) := K l*P

omit [DecidableEq L] in
theorem on_range (t : ∑ i, K i=U) (a : Tag.complete K) (r : GroundRelation.density R)
    (c : Partition.Sharp C) (e : Recall.error (Partition.branch K R) C=0) (i : L) :
    K i * fit R R = C i*U*fit R R := by
  rw [fit,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc (C i*U),
    ← Matrix.mul_assoc (C i*U),Partition.align_reader a r t c e i]

omit [DecidableEq L] in
theorem everywhere (t : ∑ i, K i=U) (a : Tag.complete K) (r : GroundRelation.density R)
    (c : Partition.Sharp C) (e : Recall.error (Partition.branch K R) C=0)
    (s : S.IsHermitian) (b : fit R R*S=S) :
    archive K S=archive C (channel U S) := by
  have h (i : L) : K i*S=C i*U*S := by
    rw [← b,← Matrix.mul_assoc,on_range t a r c e,Matrix.mul_assoc (C i*U)]
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  rw [archive_block,archive_block,Twin.equal_block s (h x) (h y)]

omit [DecidableEq L] in
theorem occupied_separate (a : Tag.complete K) (r : GroundRelation.density R)
    (h : Partition.single K R) : separate (restrict K (fit R R)) := by
  obtain ⟨C,S,c,g⟩ := h
  have e : Recall.error (Partition.branch K R) C=0 := by
    apply (Recall.perfect (Partition.source_of a r) c.parent).mpr
    intro i
    rw [show Partition.branch K R i=Partition.branch C S i from Partition.blocks_of_equal g i i]
    exact c.recovers S i
  intro l b n
  rw [restrict,restrict,on_range rfl a r c e,on_range rfl a r c e,
    conjTranspose_mul,conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (C l)ᴴ (C b),sharp_separates c l b n]
  simp

end ClockFlow.Paired
