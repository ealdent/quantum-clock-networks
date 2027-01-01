import ClockFlow.CompareCeiling

/-! Compatible validation gives a linear bound. Swapping the two
answers of a binary reader supplies the complementary bound. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}
variable {J K₀ T₀ G₀ : Bool → Operator I}

theorem local_difference (s : source W R) (k : source K R) (g : parent G)
    (t : ∀ i, effect (T i)) (c : ∀ i, Commute (G i) (T i)) :
    |score W T-score K T| ≤ error W G+error K G := by
  apply (abs_sub_le _ (score (snapshot G R) T) _).trans
  rw [abs_sub_comm _ (score K T)]
  exact add_le_add (compatible s g t c) (compatible k g t c)

def reversed (G : Bool → Operator I) := fun i => 1-G i

theorem parent_reversed (g : parent G₀) : parent (reversed G₀) := by
  have h := g.2
  rw [Fintype.sum_bool] at h
  refine ⟨fun i => sub_nonneg.mpr (member g i).2,?_⟩
  rw [Fintype.sum_bool,reversed]
  change 1-G₀ true+(1-G₀ false)=1
  rw [show 1-G₀ true+(1-G₀ false)=1+1-(G₀ true+G₀ false) by abel,h,add_sub_cancel_right]

theorem reverse_error (s : source J R) (G : Bool → Operator I) :
    error J (reversed G)=1-error J G := by
  unfold error reversed
  rw [complement s.mass_eq]

theorem local_binary (s : source J R) (k : source K₀ R) (g : parent G₀)
    (t : ∀ i, effect (T₀ i)) (c : ∀ i, Commute (G₀ i) (T₀ i)) :
    |score J T₀-score K₀ T₀| ≤ min (error J G₀+error K₀ G₀) (2-(error J G₀+error K₀ G₀)) := by
  have m := local_difference s k (parent_reversed g) t
    (fun i => (Commute.one_left _).sub_left (c i))
  rw [reverse_error s,reverse_error k] at m
  exact le_min (local_difference s k g t c) (by linarith)

end ClockFlow.Recall
