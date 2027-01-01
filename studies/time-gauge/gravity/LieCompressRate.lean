import LieCompressGraph

/-! # A bounded positive second moment ties the generator entry to the pulse derivative -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}


private theorem evolve_star {A : Op X} (hA : IsSelfAdjoint A) (t : ℝ) :
    adjoint (evolve A t) = evolve A (-t) := by
  have he : evolve A t * adjoint (evolve A t) = 1 :=
    (unitary.mem_iff.mp (evolve_unitary hA t)).2
  calc
    _ = evolve A (-t) * evolve A t * adjoint (evolve A t) := by rw [evolve_inverse,one_mul]
    _ = _ := by rw [mul_assoc,he,mul_one]

private theorem derivative_error {A : Op X} (hA : IsSelfAdjoint A) (w x : X) (t : ℝ) :
    HasDerivAt (fun s => ⟪w,evolve A s x⟫_ℂ - s • (Complex.I * ⟪w,A x⟫_ℂ))
      (Complex.I * ⟪evolve A (-t) w - w,A x⟫_ℂ) t := by
  have hh : HasDerivAt (fun s => evolve A s x)
      (evolve A t (Complex.I • A x)) t := by
    simp_rw [real_evolve]
    exact ((ContinuousLinearMap.apply ℂ X x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const (Complex.I • A) t)
  have hd := ((hasDerivAt_const t w).inner ℂ hh).sub
    ((hasDerivAt_id' t).smul_const (Complex.I * ⟪w,A x⟫_ℂ))
  rw [inner_zero_left,add_zero,one_smul,← adjoint_inner_left (evolve A t),evolve_star hA,
    inner_smul_right,← mul_sub,← inner_sub_left] at hd
  exact hd

theorem pulse_error {A : Op X} (hA : IsSelfAdjoint A) {w x : X} {r T M : ℝ}
    (hr : 0 ≤ r) (hm : ‖A x‖ ≤ M)
    (hu : ∀ s : ℝ, |s| ≤ T → ‖evolve A s w - w‖ ≤ r) (t : ℝ) (ht : |t| ≤ T) :
    ‖⟪w,evolve A t x⟫_ℂ - t • (Complex.I * ⟪w,A x⟫_ℂ) - ⟪w,x⟫_ℂ‖ ≤ r*M*|t| := by
  have hT := (abs_nonneg t).trans ht
  have hu' (s : ℝ) (hs : s ∈ Set.Icc (-T) T) :
      ‖Complex.I * ⟪evolve A (-s) w - w,A x⟫_ℂ‖ ≤ r*M := by
    rw [norm_mul,Complex.norm_I,one_mul]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      (hu (-s) (by rw [abs_neg];exact abs_le.mpr hs)) hm (norm_nonneg _) hr)
  have he := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (derivative_error hA w x s).hasDerivWithinAt) hu'
    (show (0:ℝ) ∈ Set.Icc (-T) T from ⟨by linarith,hT⟩) (show t ∈ Set.Icc (-T) T from abs_le.mp ht)
  have hz : evolve A 0 = 1 := by simp [evolve,NormedSpace.exp_zero]
  simpa only [hz,ContinuousLinearMap.one_apply,zero_smul,sub_zero,Real.norm_eq_abs] using he

/-- No relation between a limit generator and the regulator matrices is
assumed. A bound on the right test vector along a subsequence suffices. -/
theorem forced_derivative {U : ℝ → Op X} (hU : UnitaryGroup U) {A : ℕ → Op X}
    (hA : ∀ n, IsSelfAdjoint (A n)) (ha : Approximates U (fun n => evolve (A n)))
    {w x : X} {M : ℝ} (hm : ∃ᶠ n in atTop, ‖A n x‖ ≤ M) {z : ℂ}
    (hz : Tendsto (fun n => ⟪w,A n x⟫_ℂ) atTop (𝓝 z)) :
    HasDerivAt (fun t => ⟪w,U t x⟫_ℂ) (Complex.I * z) (0:ℝ) := by
  have hM : 0 ≤ M := by obtain ⟨n,hn⟩ := hm.exists;exact (norm_nonneg _).trans hn
  refine hasDerivAt_iff_tendsto_slope_zero.mpr (Metric.tendsto_nhds.mpr fun δ hδ => ?_)
  let r := δ/(M+1)
  have hr : 0 < r := by unfold r;positivity
  have he : r*M < δ := by
    have he : r*(M+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [hr,he]
  have hc : Tendsto (fun s => U s w) (𝓝 0) (𝓝 w) := by
    simpa only [hU.zero,ContinuousLinearMap.one_apply] using (hU.strong w).tendsto 0
  obtain ⟨L,hL,hl⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hc (r/2) (by positivity))
  have hu : ∀ᶠ n in atTop, ∀ s : ℝ, |s| ≤ L/2 → ‖evolve (A n) s w-w‖ ≤ r := by
    filter_upwards [ha w (L/2) (r/2) (by positivity)] with n hn s hs
    have hh := hl (y:=s) (by rw [Real.dist_0_eq_abs];linarith only [hs,hL])
    rw [dist_eq_norm] at hh
    exact (norm_sub_le_norm_sub_add_norm_sub _ (U s w) _).trans
      ((add_le_add (hn s hs).le hh.le).trans_eq (add_halves r))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) (show 0 < L/2 by positivity))] with t ht ht'
  have ht0 : t ≠ 0 := ht
  have htL : |t| ≤ L/2 := by
    rw [Metric.mem_ball,Real.dist_0_eq_abs] at ht'
    exact ht'.le
  have htend : Tendsto (fun n => evolve (A n) t x) atTop (𝓝 (U t x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ha x |t| ε hε] with n hn
    rw [dist_eq_norm]
    exact hn t le_rfl
  have hbound : ‖⟪w,U t x⟫_ℂ - t • (Complex.I * z) - ⟪w,x⟫_ℂ‖ ≤ r*M*|t| := by
    have hu' := ((((tendsto_const_nhds (x:=w)).inner (𝕜:=ℂ) htend).sub
      ((hz.const_mul Complex.I).const_smul t)).sub_const ⟪w,x⟫_ℂ).norm
    apply le_of_tendsto_of_frequently hu'
    exact (hm.and_eventually hu).mono fun n hn => pulse_error (hA n) hr.le hn.1 hn.2 t htL
  rw [dist_eq_norm,zero_add,hU.zero,ContinuousLinearMap.one_apply,
    ← inv_smul_smul₀ ht0 (Complex.I*z),← smul_sub,sub_right_comm,norm_smul,norm_inv,Real.norm_eq_abs]
  exact (inv_mul_le_iff₀ (abs_pos.mpr ht0)).mpr
    (by rw [mul_comm |t|];exact hbound) |>.trans_lt he

/-- A mismatch between one chosen entry and the actual limiting pulse
derivative forces divergence of the corresponding positive second moment. -/
theorem Matches.mismatch {b : HilbertBasis ℕ ℂ X} {T : Bracket ι → Mat ℕ}
    {V R : ℕ → ι → Op X} (h : Matches b T V R) {U : ℝ → Op X}
    (hU : UnitaryGroup U) (a : ι) (ha : Approximates U (fun n => evolve (R n a)))
    {i j : ℕ} (hm : ¬ HasDerivAt (fun t => ⟪b i,U t (b j)⟫_ℂ)
      (Complex.I * T (.gen a) i j) (0:ℝ)) :
    Tendsto (fun n => ‖R n a (b j)‖^2) atTop atTop := by
  have hz : Tendsto (fun n => ⟪b i,R n a (b j)⟫_ℂ) atTop (𝓝 (T (.gen a) i j)) :=
    tendsto_const_nhds.congr' ((h.entries (.gen a) i j).mono fun _ hn => hn.symm)
  refine tendsto_atTop.2 fun M => ?_
  by_contra ht
  have hf : ∃ᶠ n in atTop, ‖R n a (b j)‖^2 < M := by
    simpa only [Filter.Frequently,not_lt] using ht
  have hb : ∃ᶠ n in atTop, ‖R n a (b j)‖ ≤ M+1 := hf.mono fun n hn =>
    by nlinarith only [hn,sq_nonneg (‖R n a (b j)‖-1)]
  exact hm (forced_derivative hU (fun n => h.hermitian n a) ha hb hz)

#print axioms Matches.mismatch
#print axioms pulse_error
#print axioms forced_derivative
end ADM.Quantum.LieCompress
