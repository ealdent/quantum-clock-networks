import ClockFlow.RecallNull

/-! Perfectly readable branches are already determined by the
original state and that reader. This also fixes every conditional state
with nonzero probability. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

theorem exact_block (s : source W R) (g : parent G) (e : error W G=0) (i j : L)
    (h : i≠j) : G i*W j=0 := by
  have k := (perfect s g).mp e j
  have z : (1-G j)*W j=0 := by rw [Matrix.sub_mul,Matrix.one_mul,k,sub_self]
  apply dot_zero (s.pos j) (g.1 i)
  apply le_antisymm _ (positive_dot (s.pos j) (g.1 i))
  exact (dot_mono (s.pos j) (different g h)).trans_eq (by rw [dot_symm,dot,z]; simp)

theorem determined (s : source W R) (g : parent G) (e : error W G=0) (i : L) :
    G i*R=W i := by
  rw [← s.add,Matrix.mul_sum,sum_eq_single i]
  · exact (perfect s g).mp e i
  · exact fun j _ h => exact_block s g e i j (Ne.symm h)
  simp

theorem resident (s : source W R) (g : parent G) (e : error W G=0) (i : L) :
    Commute (G i) R :=
  (commute_iff_mul_nonneg (g.1 i) s.total).mpr (by rw [determined s g e]; exact s.pos i)

theorem recover (s : source W R) (g : parent G) (e : error W G=0) :
    snapshot G R=W := by
  funext i
  have k := sqrt_commutes (nonneg_iff_posSemidef.mp (g.1 i)) (resident s g e i)
  rw [snapshot,rebuild,channel,(root_herm _).eq,Matrix.mul_assoc,← k.eq,
    ← Matrix.mul_assoc,root_self (g.1 i),determined s g e]

theorem unique (s : source W R) (b : source K R) (g : parent G)
    (e : error W G=0) (f : error K G=0) : W=K :=
  (recover s g e).symm.trans (recover b g f)

theorem exclusive (s : source W R) (g : parent G) (e : error W G=0) (i j : L)
    (h : i≠j) : W i*W j=0 := by
  rw [← determined s g e i,(resident s g e i).eq,Matrix.mul_assoc,
    exact_block s g e i j h,Matrix.mul_zero]

end ClockFlow.Recall
