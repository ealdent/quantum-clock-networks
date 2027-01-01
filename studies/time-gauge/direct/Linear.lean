import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NoncommRing

/- A linear equation with bounded and continuous coefficients has a solution for all later values, for every start. -/
namespace Linear
open Set Filter Topology MeasureTheory intervalIntegral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The steps of the usual iteration. -/
noncomputable def step (A : ℝ → F →L[ℝ] F) (w : ℝ) (c : F) : ℕ → ℝ → F
  | 0 => fun _ => c
  | n + 1 => fun t => ∫ u in w..t, A u (step A w c n u)

variable {A : ℝ → F →L[ℝ] F} {w C : ℝ} {c : F}

omit [CompleteSpace F] in
theorem step_cont (hA : Continuous A) (n : ℕ) : Continuous (step A w c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_primitive (fun a b => (hA.clm_apply ih).intervalIntegrable a b) w

theorem step_deriv (hA : Continuous A) (n : ℕ) (t : ℝ) : HasDerivAt (step A w c (n + 1)) (A t (step A w c n t)) t :=
  ((hA.clm_apply (step_cont hA n)).integral_hasStrictDerivAt w t).hasDerivAt

theorem step_le (hA : Continuous A) (hC : ∀ t, ‖A t‖ ≤ C) (n : ℕ) : ∀ t, w ≤ t → ‖step A w c n t‖ ≤ ‖c‖ * ((C * (t - w)) ^ n / n.factorial) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  induction n with
  | zero => intro t _; simp [step]
  | succ n ih =>
    intro t ht
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := step A w c (n + 1)) (f' := fun t => A t (step A w c n t)) (a := w) (b := t)
      (B := fun t => ‖c‖ * ((C * (t - w)) ^ (n + 1) / (n + 1).factorial)) (B' := fun t => ‖c‖ * (C * ((C * (t - w)) ^ n / n.factorial)))
      (step_cont hA (n + 1)).continuousOn (fun u _ => (step_deriv hA n u).hasDerivWithinAt) (by simp [step])
      (fun u => by
        have h := ((((hasDerivAt_id u).sub_const w).const_mul C).pow (n + 1)).div_const ((n + 1).factorial : ℝ)
        refine (h.const_mul ‖c‖).congr_deriv ?_
        have : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by rw [Nat.factorial_succ]; push_cast; ring
        have := Nat.factorial_pos n
        simp only [id, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, *]
        field_simp)
      (fun u hu => by
        calc _ ≤ ‖A u‖ * ‖step A w c n u‖ := (A u).le_opNorm _
          _ ≤ C * (‖c‖ * ((C * (u - w)) ^ n / n.factorial)) := by gcongr; exacts [hC u, ih u hu.1]
          _ = _ := by ring)
    exact this (right_mem_Icc.mpr ht)

/-- **A solution exists.** -/
theorem exists_solution (hA : Continuous A) (hC : ∀ t, ‖A t‖ ≤ C) (w : ℝ) (c : F) : ∃ X : ℝ → F, X w = c ∧ (∀ T, ContinuousOn X (Icc w T)) ∧
    (∀ t, w ≤ t → HasDerivWithinAt X (A t (X t)) (Ici t) t) ∧ ∀ t, w < t → HasDerivAt X (A t (X t)) t := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have sum : ∀ T, Summable fun n : ℕ => ‖c‖ * ((C * (T - w)) ^ n / n.factorial) := fun T => (Real.summable_pow_div_factorial _).mul_left _
  have mono : ∀ (T : ℝ) (n : ℕ) (t : ℝ), t ∈ Icc w T → ‖step A w c n t‖ ≤ ‖c‖ * ((C * (T - w)) ^ n / n.factorial) := fun T n t ht => by
    refine (step_le hA hC n t ht.1).trans ?_
    have : 0 ≤ C * (t - w) := mul_nonneg C0 (by linarith [ht.1])
    have : C * (t - w) ≤ C * (T - w) := by gcongr; exact ht.2
    gcongr
  have cont : ∀ T, ContinuousOn (fun t => ∑' n, step A w c n t) (Icc w T) := fun T =>
    continuousOn_tsum (fun n => (step_cont hA n).continuousOn) (sum T) (fun n u hu => mono T n u hu)
  have eq : ∀ T, ∀ u ∈ Icc w T, (∑' n, step A w c n u) = c + ∫ r in w..u, A r (∑' n, step A w c n r) := fun T u hu => by
    have s : HasSum (fun n => ∫ r in w..u, A r (step A w c n r)) (∫ r in w..u, A r (∑' n, step A w c n r)) := by
      refine hasSum_integral_of_dominated_convergence (fun n _ => C * (‖c‖ * ((C * (T - w)) ^ n / n.factorial))) (fun n => ((hA.clm_apply (step_cont hA n)).aestronglyMeasurable))
        (fun n => Eventually.of_forall fun r hr => ?_) (Eventually.of_forall fun r _ => (sum T).mul_left C) intervalIntegrable_const (Eventually.of_forall fun r hr => ?_)
      · rw [uIoc_of_le hu.1] at hr
        exact ((A r).le_opNorm _).trans (mul_le_mul (hC r) (mono T n r ⟨hr.1.le, hr.2.trans hu.2⟩) (norm_nonneg _) C0)
      · rw [uIoc_of_le hu.1] at hr
        exact (Summable.of_norm_bounded (sum T) fun n => mono T n r ⟨hr.1.le, hr.2.trans hu.2⟩).hasSum.mapL (A r)
    have k := (Summable.of_norm_bounded (sum T) fun n => mono T n u hu).tsum_eq_zero_add
    rw [k]
    exact congrArg (c + ·) s.tsum_eq
  have ci : ∀ T, ContinuousOn (fun r => A r (∑' n, step A w c n r)) (Icc w T) := fun T => hA.continuousOn.clm_apply (cont T)
  refine ⟨fun t => ∑' n, step A w c n t, ?_, cont, fun t ht => ?_, fun t ht => ?_⟩
  · show (∑' n, step A w c n w) = c
    rw [tsum_eq_single 0 fun n hn => ?_]
    · rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [step]
  · have near : Icc w (t + 1) ∈ 𝓝[>] t := mem_of_superset (Ioc_mem_nhdsGT (lt_add_one t)) fun r hr => ⟨ht.trans hr.1.le, hr.2⟩
    have near' : Icc w (t + 1) ∈ 𝓝[≥] t := mem_of_superset (Icc_mem_nhdsGE (lt_add_one t)) fun r hr => ⟨ht.trans hr.1, hr.2⟩
    have tT : t ∈ Icc w (t + 1) := ⟨ht, by linarith⟩
    have h := intervalIntegral.integral_hasDerivWithinAt_right (a := w) (b := t) (s := Ici t) (t := Ioi t) (f := fun r => A r (∑' n, step A w c n r))
      (((ci (t + 1)).mono (Icc_subset_Icc_right tT.2)).intervalIntegrable_of_Icc ht)
      ((ci (t + 1)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono (nhdsWithin_le_of_mem near)) (((ci (t + 1)) t tT).mono_of_mem_nhdsWithin near)
    refine (h.const_add c).congr_of_eventuallyEq ?_ (eq _ t tT)
    filter_upwards [near'] with u hu using eq _ u hu
  · have near : Icc w (t + 1) ∈ 𝓝 t := Icc_mem_nhds ht (lt_add_one t)
    have h := intervalIntegral.integral_hasDerivAt_right (a := w) (b := t) (f := fun r => A r (∑' n, step A w c n r))
      (((ci (t + 1)).mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc ht.le)
      ((ci (t + 1)).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t |>.filter_mono (by rw [nhdsWithin_eq_nhds.mpr near])) ((ci (t + 1)).continuousAt near)
    refine (h.const_add c).congr_of_eventuallyEq ?_
    filter_upwards [near] with u hu using eq _ u hu

omit [CompleteSpace F] in
/-- What starts at zero and grows only by itself stays zero. -/
theorem stays_zero {R R' : ℝ → F} {w T C : ℝ} (cont : ContinuousOn R (Icc w T)) (d : ∀ t ∈ Ico w T, HasDerivWithinAt R (R' t) (Ici t) t)
    (b : ∀ t ∈ Ico w T, ‖R' t‖ ≤ C * ‖R t‖) (z : R w = 0) : ∀ t ∈ Icc w T, R t = 0 := fun t ht => by
  have key : ∀ ε : ℝ, 0 < ε → ‖R t‖ ≤ ε * Real.exp ((C + 1) * (t - w)) := fun ε hε => by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f' := R') (B := fun u => ε * Real.exp ((C + 1) * (u - w))) (B' := fun u => (C + 1) * (ε * Real.exp ((C + 1) * (u - w)))) cont d (by rw [z, norm_zero]; positivity)
      (fun u => ?_) (fun u hu e => ?_) ht
    · exact (((((hasDerivAt_id u).sub_const w).const_mul (C + 1)).exp).const_mul ε).congr_deriv (by simp; ring)
    · have := b u hu
      have : 0 < ε * Real.exp ((C + 1) * (u - w)) := by positivity
      rw [e] at *
      linarith
  have : ‖R t‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have p := Real.exp_pos ((C + 1) * (t - w))
    have := key (δ / Real.exp ((C + 1) * (t - w))) (by positivity)
    rwa [div_mul_cancel₀ _ p.ne', ← zero_add δ] at this
  exact norm_le_zero_iff.mp this

/-- **A solution exists through every state at every value.** -/
theorem through (hA : Continuous A) (hC : ∀ t, ‖A t‖ ≤ C) {w S : ℝ} (hS : w < S) (c : F) : ∃ z : ℝ → F, z S = c ∧ ∀ t, w < t → HasDerivAt z (A t (z t)) t := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let m := ContinuousLinearMap.mul ℝ (F →L[ℝ] F)
  obtain ⟨X, X0, cX, rX, dX⟩ := exists_solution (A := fun t => m (A t)) (m.continuous.comp hA) (fun t => (ContinuousLinearMap.opNorm_mul_apply_le ℝ (F →L[ℝ] F) (A t)).trans (hC t)) w 1
  obtain ⟨Y, Y0, cY, rY, -⟩ := exists_solution (A := fun t => m.flip (-A t)) (m.flip.continuous.comp hA.neg) (C := C)
    (fun t => (ContinuousLinearMap.opNorm_le_bound _ C0 fun B => by
      show ‖B * -A t‖ ≤ _
      calc _ ≤ ‖B‖ * ‖-A t‖ := norm_mul_le _ _
        _ ≤ ‖B‖ * C := by rw [norm_neg]; gcongr; exact hC t
        _ = _ := mul_comm _ _)) w 1
  have one : X S * Y S - 1 = 0 := by
    refine stays_zero (R := fun t => X t * Y t - 1) (R' := fun t => (A t * X t) * Y t + X t * (Y t * -A t)) (w := w) (T := S) (C := 2 * C) (((cX S).mul (cY S)).sub continuousOn_const)
      (fun t ht => ((rX t ht.1).mul (rY t ht.1)).sub_const 1) (fun t ht => ?_) (by simp [X0, Y0]) S (right_mem_Icc.mpr hS.le)
    have e : (A t * X t) * Y t + X t * (Y t * -A t) = A t * (X t * Y t - 1) - (X t * Y t - 1) * A t := by noncomm_ring
    show ‖(A t * X t) * Y t + X t * (Y t * -A t)‖ ≤ 2 * C * ‖X t * Y t - 1‖
    rw [e]
    calc _ ≤ ‖A t‖ * ‖X t * Y t - 1‖ + ‖X t * Y t - 1‖ * ‖A t‖ := (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ C * ‖X t * Y t - 1‖ + ‖X t * Y t - 1‖ * C := by gcongr <;> exact hC t
      _ = _ := by ring
  refine ⟨fun t => X t (Y S c), ?_, fun t ht => ?_⟩
  · exact congrArg (fun B : F →L[ℝ] F => B c) (sub_eq_zero.mp one)
  · exact ((dX t ht).clm_apply (hasDerivAt_const t (Y S c))).congr_deriv (by simp [m])

end Linear

#print axioms Linear.exists_solution
#print axioms Linear.stays_zero
#print axioms Linear.through
