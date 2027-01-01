import ClockFlow.RecallBranch

/-! The source and the resident's fixed reader suffice to define
the static alternative. The candidate decomposition is used only in
calculating its error. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

structure source (W : L → Operator I) (R : Operator I) : Prop where
  pos : ∀ i, 0 ≤ W i
  add : ∑ i, W i=R
  unit : mass R=1

def score (W T : L → Operator I) := ∑ i, dot (W i) (T i)
def snapshot (G : L → Operator I) (R : Operator I) := fun i => rebuild (G i) R
def error (W G : L → Operator I) := 1-score W G

omit [DecidableEq I] in
theorem source.total (s : source W R) : 0 ≤ R := by
  rw [← s.add]
  exact sum_nonneg fun i _ => s.pos i

omit [DecidableEq I] in
theorem source.mass_eq (s : source W R) : ∑ i, mass (W i)=1 := by
  unfold mass
  rw [← Complex.re_sum,← trace_sum,s.add]
  exact s.unit

theorem member (g : parent G) (i : L) : effect (G i) :=
  ⟨g.1 i,(single_le_sum (f:=G) (fun j _ => g.1 j) (mem_univ i)).trans_eq g.2⟩

omit [DecidableEq I] in
theorem source.missing (s : source W R) (G : L → Operator I) :
    ∑ i, missed (W i) (G i)=error W G := by
  simp only [missed,sum_sub_distrib,s.mass_eq,error,score]

omit [DecidableEq I] in
theorem source.contains (s : source W R) (i : L) : W i ≤ R :=
  (single_le_sum (f:=W) (fun j _ => s.pos j) (mem_univ i)).trans_eq s.add

theorem source.interval (s : source W R) (g : parent G) : error W G ∈ Set.Icc 0 1 := by
  rw [← s.missing,← s.mass_eq]
  exact ⟨sum_nonneg fun i _ => (loss_limits (s.pos i) (member g i)).1,
    sum_le_sum fun i _ => (loss_limits (s.pos i) (member g i)).2⟩

theorem snapshot_mass (s : source W R) (g : parent G) : ∑ i, mass (snapshot G R i)=1 := by
  simp only [snapshot,fun i => recovered_mass R (g.1 i),dot_symm R]
  rw [dot_sum,g.2,dot_symm,dot_max,s.unit]

end ClockFlow.Recall
