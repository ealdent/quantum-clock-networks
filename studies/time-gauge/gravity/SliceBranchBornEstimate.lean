import SliceBranchBornBase

/-! # Branch probabilities under imperfect separation by a single effect -/
noncomputable section
namespace ADM.Slice.Branch
open Pair
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x y : E} {α β : ℂ} {ε d : ℝ} {A B : Op E}

omit [CompleteSpace E] in
theorem born_compl (A : Op E) (v : E) : born (1-A) v = ‖v‖^2 - born A v := by
  rw [born,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  exact congrArg (· - born A v) (born_one v)

omit [CompleteSpace E] in
theorem normalized_range (hA : ∀ v, 0 ≤ born A v ∧ born A v ≤ ‖v‖^2) (z : E) :
    0 ≤ born A (normalized z) ∧ born A (normalized z) ≤ 1 := by
  refine ⟨(hA _).1,(hA _).2.trans ?_⟩
  by_cases hz : z = 0
  · simp [hz,normalized]
  rw [normalized_unit hz,one_pow]

/-- The normalized discrepancy is a convex combination of the unnormalized
discrepancies for the event and its complement (with opposite signs). -/
theorem normalized_interference (ha : IsSelfAdjoint A)
    (hA : ∀ v, 0 ≤ born A v ∧ born A v ≤ ‖v‖^2)
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : ‖⟪x,A y⟫_ℂ‖ ≤ d) (hn : ‖⟪x,(1-A) y⟫_ℂ‖ ≤ d) :
    |born A (normalized (α • x + β • y)) - (‖α‖^2 * born A x + ‖β‖^2 * born A y)| ≤ d := by
  let z := α • x + β • y
  let p := born A (normalized z)
  let m := ‖α‖^2 * born A x + ‖β‖^2 * born A y
  have hr : 0 ≤ p ∧ p ≤ 1 := normalized_range hA z
  have h₀ : |born A z - m| ≤ d := (interference ha hw x y).trans hp
  have h₁ : |born (1-A) z - (1-m)| ≤ d := by
    have hs := (interference ((show IsSelfAdjoint (1:Op E) from star_one _).sub ha)
      hw x y).trans hn
    have he : ‖α‖^2 * born (1-A) x + ‖β‖^2 * born (1-A) y = 1 - m := by
      rw [born_compl,born_compl,hx,hy]
      unfold m
      linarith only [hw]
    rwa [he] at hs
  have hi : p - m = (1-p)*(born A z-m) - p*(born (1-A) z-(1-m)) := by
    rw [born_compl,restore A z]
    unfold p
    ring
  change |p - m| ≤ d
  rw [hi]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left h₁ hr.1)).trans_eq (by ring)

/-- A positive contraction has A² ≤ A in the quadratic form sense. -/
theorem square_le (ha : IsSelfAdjoint A)
    (hA : ∀ v, 0 ≤ born A v ∧ born A v ≤ ‖v‖^2) (v : E) :
    ‖A v‖^2 ≤ born A v := by
  let D : Confidence.Event.Test E := ⟨A,ha,hA⟩
  have h := D.detector.event_sq_le {true} v
  rw [Resolve.Detector.event,Finset.sum_singleton] at h
  exact h

/-- Applies equally to a different effect B whose acceptance on the second
branch is bounded by that of the separating test. -/
theorem off_diagonal (hb : IsSelfAdjoint B)
    (hB : ∀ v, 0 ≤ born B v ∧ born B v ≤ ‖v‖^2)
    (hx : ‖x‖ = 1) (hn : born B y ≤ ε) : ‖⟪x,B y⟫_ℂ‖ ≤ Real.sqrt ε := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hx,one_mul]
  exact Real.le_sqrt_of_sq_le ((square_le hb hB y).trans hn)

theorem off_diagonal_left (hb : IsSelfAdjoint B)
    (hB : ∀ v, 0 ≤ born B v ∧ born B v ≤ ‖v‖^2)
    (hy : ‖y‖ = 1) (hp : born B x ≤ ε) : ‖⟪x,B y⟫_ℂ‖ ≤ Real.sqrt ε := by
  have hs : ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ := hb.isSymmetric _ _
  rw [← hs,norm_inner_symm (𝕜:=ℂ)]
  exact off_diagonal hb hB hy hp

theorem overlap (ha : IsSelfAdjoint A)
    (hA : ∀ v, 0 ≤ born A v ∧ born A v ≤ ‖v‖^2)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hp : 1-ε ≤ born A x) (hn : born A y ≤ ε) :
    ‖⟪x,A y⟫_ℂ‖ ≤ Real.sqrt ε ∧ ‖⟪x,(1-A) y⟫_ℂ‖ ≤ Real.sqrt ε ∧
      ‖⟪x,y⟫_ℂ‖ ≤ 2 * Real.sqrt ε := by
  have h₀ := off_diagonal ha hA hx hn
  have h₁ : ‖⟪x,(1-A) y⟫_ℂ‖ ≤ Real.sqrt ε := by
    refine off_diagonal_left ((show IsSelfAdjoint (1:Op E) from star_one _).sub ha) ?_ hy ?_
    · intro v
      rw [born_compl]
      exact ⟨sub_nonneg.mpr (hA v).2,sub_le_self _ (hA v).1⟩
    · rw [born_compl,hx,one_pow]
      linarith only [hp]
  refine ⟨h₀,h₁,?_⟩
  have hs : ⟪x,y⟫_ℂ = ⟪x,A y⟫_ℂ + ⟪x,(1-A) y⟫_ℂ := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_right,
      add_sub_cancel]
  rw [hs,two_mul]
  exact (norm_add_le _ _).trans (add_le_add h₀ h₁)

/-- No orthogonality hypothesis. The same constant works for both Born
weights and normalized Born probabilities, uniformly in the relative phase. -/
theorem separated (ha : IsSelfAdjoint A)
    (hA : ∀ v, 0 ≤ born A v ∧ born A v ≤ ‖v‖^2)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ‖α‖^2 + ‖β‖^2 = 1)
    (hp : 1-ε ≤ born A x) (hn : born A y ≤ ε) :
    let z := α • x + β • y
    |‖z‖^2 - 1| ≤ 2*Real.sqrt ε ∧
    |born A z - ‖α‖^2| ≤ ε + Real.sqrt ε ∧
    |born A (normalized z) - ‖α‖^2| ≤ ε + Real.sqrt ε := by
  obtain ⟨h₀,h₁,ho⟩ := overlap ha hA hx hy hp hn
  let m := ‖α‖^2 * born A x + ‖β‖^2 * born A y
  have hm : |m - ‖α‖^2| ≤ ε := by
    have hu := (hA x).2
    rw [hx,one_pow] at hu
    have hv : m - ‖α‖^2 = ‖α‖^2 * (born A x - 1) + ‖β‖^2 * born A y := by
      unfold m
      ring
    rw [hv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖α‖),abs_of_nonneg (sq_nonneg ‖β‖),
      abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonneg (hA y).1]
    refine (add_le_add (mul_le_mul_of_nonneg_left (show -(born A x - 1) ≤ ε by
      linarith only [hp]) (sq_nonneg _)) (mul_le_mul_of_nonneg_left hn (sq_nonneg _))).trans ?_
    rw [← add_mul,hw,one_mul]
  have close (a : ℝ) (hv : |a - m| ≤ Real.sqrt ε) : |a - ‖α‖^2| ≤ ε + Real.sqrt ε := by
    rw [add_comm ε]
    exact (abs_sub_le a m _).trans (add_le_add hv hm)
  exact ⟨(norm_interference hx hy hw).trans ho,close _ ((interference ha hw x y).trans h₀),
    close _ (normalized_interference ha hA hx hy hw h₀ h₁)⟩

omit [CompleteSpace E] in
theorem normalized_ready {z : E} (h : |‖z‖^2 - 1| ≤ 2*Real.sqrt ε) (he : ε ≤ 1/16) :
    1/2 ≤ ‖z‖^2 ∧ ‖normalized z‖ = 1 := by
  have hu : Real.sqrt ε ≤ 1/4 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,by linarith only [he]⟩
  have hl : 1/2 ≤ ‖z‖^2 := by linarith only [(abs_le.mp h).1,hu]
  refine ⟨hl,normalized_unit ?_⟩
  intro hz
  rw [hz,norm_zero] at hl
  norm_num at hl

#print axioms normalized_interference
#print axioms off_diagonal
#print axioms overlap
#print axioms separated
#print axioms normalized_ready
end ADM.Slice.Branch
