import SliceGroup

/-! # Closed commutator bounds along an orbit, requiring only strong continuity -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U Z : ℝ → Op E} {Y : Op E}

private theorem unitary_norm (hu : GroupLaw U) (t : ℝ) (x : E) : ‖U t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) (U t x),hu.inner,← norm_eq_sqrt_re_inner]

private theorem unitary_transfer (hu : GroupLaw U) (t : ℝ) (A B : Op E)
    (h : A * U t = U t * B) : ‖A‖ = ‖B‖ := by
  have h' (x : E) : ‖A (U t x)‖ = ‖B x‖ := by
    rw [← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.mul_apply,unitary_norm hu]
  apply le_antisymm
  · refine A.opNorm_le_bound (norm_nonneg _) fun x => ?_
    have e : U t (U (-t) x) = x := by
      rw [← ContinuousLinearMap.mul_apply,← hu.add,add_neg_cancel,hu.zero,
        ContinuousLinearMap.one_apply]
    calc
      _ = ‖B (U (-t) x)‖ := by rw [← h',e]
      _ ≤ _ := by simpa only [unitary_norm hu] using B.le_opNorm (U (-t) x)
  · refine B.opNorm_le_bound (norm_nonneg _) fun x => ?_
    rw [← h']
    simpa only [unitary_norm hu] using A.le_opNorm (U t x)

variable [CompleteSpace E]
theorem Orbit.expressed (hu : GroupLaw U) (ho : Orbit U Y Z) (t : ℝ) :
    Z t = U (-t) * Y * U t := by
  rw [mul_assoc,← ho.inter,← mul_assoc,← hu.add,neg_add_cancel,hu.zero,one_mul]

theorem Orbit.strong_continuous (hu : GroupLaw U) (ho : Orbit U Y Z) (x : E) :
    Continuous (fun t => Z t x) := by
  have h : Continuous (fun t => U t x) :=
    hu.joint.comp (continuous_id.prodMk continuous_const)
  simp_rw [ho.expressed hu, ContinuousLinearMap.mul_apply]
  exact hu.joint.comp (continuous_id.neg.prodMk (Y.continuous.comp h))

/-- Exact stationarity of the commutator norm under joint time shifts. -/
theorem Orbit.defect_difference (hu : GroupLaw U) (ho : Orbit U Y Z) (t s : ℝ) :
    defect Y (Z (s-t)) = defect (Z t) (Z s) := by
  have e : U t * Z s = Z (s-t) * U t := by
    calc
      _ = U (-(s-t)) * U s * Z s := by rw [← hu.add,show -(s-t)+s=t by ring]
      _ = U (-(s-t)) * Y * U s := by rw [mul_assoc,ho.inter,mul_assoc]
      _ = _ := by rw [ho.expressed hu (s-t),mul_assoc (U _ * Y),← hu.add,sub_add_cancel]
  unfold defect
  congr 1
  apply unitary_transfer hu t
  rw [sub_mul,mul_sub,← mul_assoc (U t),← mul_assoc (U t),ho.inter,e,
    mul_assoc Y,← e,mul_assoc (Z _),← ho.inter,← mul_assoc,← mul_assoc,ho.inter t,e]

/-- The defect need not be norm-continuous. Test its upper bound on
every vector to obtain a closed set in the time parameter. -/
theorem Orbit.closed_defect (hu : GroupLaw U) (ho : Orbit U Y Z)
    (b : ℝ → ℝ) (hb : Continuous b) (hn : ∀ t, 0 ≤ b t) :
    IsClosed {t | defect Y (Z t) ≤ b t} := by
  let R (t : ℝ) := Y * Z t - Z t * Y
  have he : {t | defect Y (Z t) ≤ b t} =
      ⋂ x : E, {t | ‖R t x‖ ≤ Real.sqrt (b t) * ‖x‖} := by
    ext t
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    change ‖R t‖ ^ 2 ≤ b t ↔ _
    rw [← Real.le_sqrt (norm_nonneg _) (hn t)]
    exact ⟨fun h x => ((R t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
      fun h => (R t).opNorm_le_bound (Real.sqrt_nonneg _) h⟩
  rw [he]
  apply isClosed_iInter
  intro x
  have hc : Continuous (fun t => R t x) :=
    (Y.continuous.comp (ho.strong_continuous hu x)).sub (ho.strong_continuous hu (Y x))
  exact isClosed_le hc.norm (hb.sqrt.mul continuous_const)

#print axioms Orbit.expressed
#print axioms Orbit.strong_continuous
#print axioms Orbit.defect_difference
#print axioms Orbit.closed_defect
end ADM.Slice
