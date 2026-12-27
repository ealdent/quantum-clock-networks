import ClockFlow.RecallUniversal

/-! Every static comparison is one effect on the original system.
It preserves any Hermitian charges preserved by the reader and questions. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}

def oneEffect (G T : L → Operator I) := ∑ i, rebuild (G i) (T i)

theorem transfer (R F E : Operator I) : dot (rebuild F R) E=dot R (rebuild F E) := by
  unfold dot rebuild channel
  rw [(root_herm F).eq,Matrix.mul_assoc _ (CFC.sqrt F) E,trace_mul_cycle,trace_mul_comm]

theorem snapshot_one (R : Operator I) (G T : L → Operator I) :
    score (snapshot G R) T=dot R (oneEffect G T) := by
  simp only [snapshot,score,transfer]
  simp only [oneEffect,dot,Matrix.mul_sum,trace_sum,Complex.re_sum]

theorem single_effect (g : parent G) (t : ∀ i, effect (T i)) : effect (oneEffect G T) := by
  refine ⟨sum_nonneg fun i _ => recovered (t i).1 _,(sum_le_sum ?_).trans_eq g.2⟩
  intro i _
  exact (rebuild_mono (t i).2 (G i)).trans_eq (by
    rw [rebuild,channel,Matrix.mul_one,factor (g.1 i)])

theorem single_charge (g : parent G)
    (h : ∀ i, Commute (G i) A) (k : ∀ i, Commute (T i) A) :
    Commute (oneEffect G T) A := by
  apply Commute.sum_left
  intro i _
  have m := sqrt_commutes (nonneg_iff_posSemidef.mp (g.1 i)) (h i)
  rw [rebuild,channel,(root_herm _).eq]
  exact (m.mul_left (k i)).mul_left m

theorem one_bound (s : source W R) (g : parent G) (t : ∀ i, effect (T i)) :
    |score W T-dot R (oneEffect G T)| ≤ penalty 1 (error W G) := by
  rw [← snapshot_one]
  exact uniform s g t

theorem drift (s : source W R) (g : parent G) (t : ∀ i, effect (T i))
    {δ : ℝ} (d : ∀ E : Operator I, effect E → |dot R E-dot S E| ≤ δ) :
    |score W T-dot S (oneEffect G T)| ≤ penalty 1 (error W G)+δ :=
  (abs_sub_le _ _ _).trans (add_le_add (one_bound s g t) (d _ (single_effect g t)))

end ClockFlow.Recall
