import ClockFlow.CompareQubit

/-! For every pair of exact errors, balanced qubit branches reach the
upper bound. Both accounts use the same reader and validation rule. -/
noncomputable section
namespace ClockFlow.Recall
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {a b c d x y e f : ℝ} {P F : Qubit}

theorem tight_binary (h : e ∈ Set.Icc (0:ℝ) 1) (k : f ∈ Set.Icc (0:ℝ) 1) :
    ∃ (W K G T : Bool → Qubit),
      source W neutralBit ∧ source K neutralBit ∧
      (∀ i, mass (W i)=1/2 ∧ mass (K i)=1/2) ∧ parent G ∧
      error W G=e ∧ error K G=f ∧ (∀ i, effect (T i)) ∧
      score W T-score K T=separation e f := by
  have p : (1-2*e)^2+widthAt e^2=1 := by rw [width_sq h]; ring
  have q : (1-2*f)^2+(-widthAt f)^2=1 := by rw [neg_sq,width_sq k]; ring
  obtain ⟨x,y,m,n⟩ := direction ((1-2*e)-(1-2*f)) (widthAt e+widthAt f)
  rw [spread h k,Real.sqrt_sq (show 0 ≤ 2*separation e f by unfold separation; positivity)] at n
  refine ⟨_,_,_,_,valid_pair p,valid_pair q,fun i => ⟨pair_mass _ _ i,pair_mass _ _ i⟩,
    parent_polar north_proj,pair_error _ _,pair_error _ _,member (parent_polar (spin_proj m)),?_⟩
  rw [pair_score,pair_score]
  linarith only [n]

theorem same_error (h : e ∈ Set.Icc (0:ℝ) 1) :
    separation e e=2*Real.sqrt (e*(1-e)) := by
  rw [Real.sqrt_mul h.1,separation]
  ring

end ClockFlow.Recall
