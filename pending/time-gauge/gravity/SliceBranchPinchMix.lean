import SliceBranchPinchEstimate

/-! # Event errors for coherent inputs and their classical branch mixture -/
noncomputable section
namespace ADM.Slice.Branch
open Pair Resolve
open scoped InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype ι] {P A B : Op E} {x y : E} {α β : ℂ} {ε : ℝ}

omit [CompleteSpace E] in
theorem other_distance (P : Op E) (x : E) : ‖(1-P) x‖ = ‖P x-x‖ := by
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,norm_sub_rev]

theorem initial_separation (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hx : ‖x‖ = 1) (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) :
    1-ε^2 ≤ born P x ∧ born P y ≤ ε^2 := by
  have he := projection_born (other_self hP) (other_idem hPP) x
  rw [born_compl,hx,one_pow,other_distance] at he
  rw [projection_born hP hPP y]
  exact ⟨by linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hp 2],
    pow_le_pow_left₀ (norm_nonneg _) hn 2⟩

theorem initial_norm_error (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) :
    |‖α • x + β • y‖^2-1| ≤ 2*ε := by
  have hb (z : E) : 0 ≤ born P z ∧ born P z ≤ ‖z‖^2 := by
    rw [projection_born hP hPP]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (projection_contract hP hPP z) 2⟩
  have hs := initial_separation hP hPP hx hp hn
  have he := (separated hP hb hx hy hw hs.1 hs.2).1
  rwa [Real.sqrt_sq ((norm_nonneg _).trans hp)] at he

variable (U : E ≃ₗᵢ[ℂ] E) (D : Detector ι E)

/-- First compare the normalized input against the same joint detector on
the two branches. The detector reads the initial projection exactly. -/
theorem tagged_interference (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (S T : Finset ι) :
    let A := branchBlock P U (D.event S) + branchBlock (1-P) U (D.event T)
    |born A (normalized (α • x + β • y)) - (‖α‖^2 * born A x + ‖β‖^2 * born A y)| ≤
      2*ε := by
  have hs := initial_separation hP hPP hx hp hn
  have he := detector_mix (jointDetector hP hPP U D) (S := branchSet Finset.univ ∅)
    (ε := ε^2) hx hy hw (by rw [branch_univ]; exact hs.1)
    (by rw [branch_univ]; exact hs.2) (branchSet S T)
  rwa [branch_event,Real.sqrt_sq ((norm_nonneg _).trans hp)] at he

private theorem adjust_weights {a b u v z d c : ℝ} (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hi : |z-(‖α‖^2*a + ‖β‖^2*b)| ≤ c) (hu : |a-u| ≤ d) (hv : |b-v| ≤ d) :
    |z-(‖α‖^2*u + ‖β‖^2*v)| ≤ c+d := by
  refine (abs_sub_le z (‖α‖^2*a + ‖β‖^2*b) _).trans (add_le_add hi ?_)
  rw [show ‖α‖^2*a + ‖β‖^2*b - (‖α‖^2*u + ‖β‖^2*v) =
      ‖α‖^2*(a-u) + ‖β‖^2*(b-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖α‖),abs_of_nonneg (sq_nonneg ‖β‖)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hv (sq_nonneg _))).trans_eq (by rw [← add_mul,hw,one_mul])

/-- Allow a different late event on each of the two observed branches. -/
theorem tagged_mix (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (S T : Finset ι) :
    |born ((jointDetector hP hPP U D).event (branchSet S T)) (normalized (α • x + β • y)) -
        (‖α‖^2 * born (D.event S) (U x) + ‖β‖^2 * born (D.event T) (U y))| ≤ 4*ε := by
  rw [branch_event,show 4*ε = 2*ε + 2*ε by ring]
  apply adjust_weights hw (tagged_interference U D hP hPP hx hy hw hp hn S T)
  · exact branch_adjust D U hP hPP hx (by rwa [other_distance]) S T
  have hh := branch_adjust D U (other_self hP) (other_idem hPP) hy
    (ε := ε) (by rwa [sub_sub_cancel]) T S
  rwa [sub_sub_cancel,add_comm (branchBlock (1-P) U (D.event T))] at hh

/-- After forgetting the branch outcome, the classical mixture contains
the original evolved vectors U x and U y, without any projection. -/
theorem pinch_mix (hP : IsSelfAdjoint P) (hPP : P*P=P)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (S : Finset ι) :
    |born (pinch P U (D.event S)) (normalized (α • x + β • y)) -
        (‖α‖^2 * born (D.event S) (U x) + ‖β‖^2 * born (D.event S) (U y))| ≤ 3*ε := by
  rw [show 3*ε = 2*ε + ε by ring]
  apply adjust_weights hw (tagged_interference U D hP hPP hx hy hw hp hn S S)
  · exact pinch_adjust D U hP hPP hx (by rwa [other_distance]) S
  have hh := pinch_adjust D U (other_self hP) (other_idem hPP) hy
    (ε := ε) (by rwa [sub_sub_cancel]) S
  rwa [pinch,sub_sub_cancel,add_comm (branchBlock (1-P) U (D.event S))] at hh

#print axioms initial_norm_error
#print axioms tagged_interference
#print axioms tagged_mix
#print axioms pinch_mix
end ADM.Slice.Branch
