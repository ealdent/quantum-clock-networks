import SliceBranchPinchMix

/-! # Resolution-independent bounds for both finite outcome laws -/
noncomputable section
namespace ADM.Slice.Branch
open Pair Resolve
open scoped InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype ι] {P A B : Op E} {x y : E} {α β : ℂ} {ε : ℝ}

private theorem sum_abs_event (d : ι → ℝ) {c : ℝ}
    (h : ∀ S : Finset ι, |∑ i ∈ S, d i| ≤ c) : ∑ i, |d i| ≤ 2*c := by
  classical
  let S := Finset.univ.filter fun i => 0 ≤ d i
  have he : ∑ i, |d i| = (∑ i ∈ S, d i) - ∑ i ∈ Sᶜ, d i := by
    rw [← Finset.sum_add_sum_compl S,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
    exact Finset.sum_congr rfl fun i hi => abs_of_neg (lt_of_not_ge fun hn =>
      Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  rw [he,two_mul]
  exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (h S) (h Sᶜ)))

private theorem branchSet_sum (S T : Finset ι) (f : Bool × ι → ℝ) :
    (∑ k ∈ branchSet S T, f k) = (∑ i ∈ S, f (true,i)) + ∑ i ∈ T, f (false,i) := by
  classical
  rw [branchSet,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [↓reduceIte,Bool.false_eq_true,← Finset.sum_filter]
  simp

private theorem branchSet_all (A : Finset (Bool × ι)) :
    ∃ S T : Finset ι, A = branchSet S T := by
  classical
  refine ⟨Finset.univ.filter fun i => (true,i) ∈ A,Finset.univ.filter fun i => (false,i) ∈ A,?_⟩
  ext ⟨b,i⟩
  cases b <;> simp [branchSet]

variable (U : E ≃ₗᵢ[ℂ] E) (D : Detector ι E)

/-- Full joint law. The comparison distribution retains the classical
branch label and uses the unprojected, evolved state on that branch. -/
theorem tagged_variation (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) :
    ∑ k : Bool × ι, |born (refined P U D k) (normalized (α • x + β • y)) -
       (if k.1 then ‖α‖^2 * born (D.effect k.2) (U x)
        else ‖β‖^2 * born (D.effect k.2) (U y))| ≤ 8*ε := by
  rw [show 8*ε = 2*(4*ε) by ring]
  apply sum_abs_event
  intro A
  obtain ⟨S,T,rfl⟩ := branchSet_all A
  rw [Finset.sum_sub_distrib,branchSet_sum S T (fun k =>
    if k.1 then ‖α‖^2 * born (D.effect k.2) (U x) else ‖β‖^2 * born (D.effect k.2) (U y))]
  have he := tagged_mix U D hP hPP hx hy hw hp hn S T
  rw [born,born,born,Detector.event_sum,Detector.event_sum,Detector.event_sum] at he
  simp only [↓reduceIte,Bool.false_eq_true,← Finset.mul_sum]
  exact he

/-- Forgetting the label costs less than estimating the joint law. -/
theorem pinch_variation (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) :
    ∑ k, |born (pinch P U (D.effect k)) (normalized (α • x + β • y)) -
       (‖α‖^2 * born (D.effect k) (U x) + ‖β‖^2 * born (D.effect k) (U y))| ≤ 6*ε := by
  rw [show 6*ε = 2*(3*ε) by ring]
  apply sum_abs_event
  intro S
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have he := pinch_mix U D hP hPP hx hy hw hp hn S
  rw [← pinch_sum,born,born,born,Detector.event_sum,Detector.event_sum,
    ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum] at he
  exact he

#print axioms tagged_variation
#print axioms pinch_variation
end ADM.Slice.Branch
