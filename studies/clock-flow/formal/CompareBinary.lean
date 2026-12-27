import ClockFlow.CompareAngle

/-! Two accounts of the same marginal and reader are maximally
separated by a function of their two exact average errors. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
  {A B X Y M N R S F E : Operator I} {K G T W : L → Operator I}
variable {J K₀ T₀ G₀ : Bool → Operator I}

theorem signed_estimate (s : source J R) (k : source K₀ R) (g : parent G₀)
    (t : ∀ i, effect (T₀ i)) :
    score J T₀-score K₀ T₀ ≤ separation (error J G₀) (error K₀ G₀) := by
  have a := sign_bound_check (member g)
  have b := sign_bound_check t
  obtain ⟨m,x⟩ := quadratic_bound (quadratic s a b)
  obtain ⟨_,y⟩ := quadratic_bound (quadratic k a b)
  rw [correlation s g] at x
  rw [correlation k g] at y
  linarith only [prob_diff s k T₀,difference_angle (s.interval g) (k.interval g) m x y]

theorem two_accounts (s : source J R) (k : source K₀ R) (g : parent G₀)
    (t : ∀ i, effect (T₀ i)) :
    |score J T₀-score K₀ T₀| ≤ separation (error J G₀) (error K₀ G₀) := by
  have y := signed_estimate k s g t
  have q : separation (error K₀ G₀) (error J G₀)=separation (error J G₀) (error K₀ G₀) :=
    add_comm _ _
  rw [q] at y
  exact abs_le.mpr ⟨by linarith,signed_estimate s k g t⟩

theorem exact_reader (s : source J R) (k : source K₀ R) (g : parent G₀)
    (t : ∀ i, effect (T₀ i)) (h : error J G₀=0) :
    |score J T₀-score K₀ T₀| ≤ Real.sqrt (error K₀ G₀) := by
  simpa [separation,h] using two_accounts s k g t

end ClockFlow.Recall
