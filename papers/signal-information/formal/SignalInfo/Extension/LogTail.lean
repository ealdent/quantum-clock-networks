import SignalInfo.Extension.CfcLift

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

open scoped InnerProductSpace
open ContinuousLinearMap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Subtract the scalar part of log(A+rI) before taking any trace.
It cancels exactly between the two logarithms. -/
def resolventLog (r x : ℝ) := Real.log (max 0 x + r) - Real.log r

variable {r : ℝ}

theorem resolventCont (h : 0 < r) : Continuous (resolventLog r) :=
  (((continuous_const.max continuous_id).add continuous_const).log fun _ =>
    (add_pos_of_nonneg_of_pos (le_max_left _ _) h).ne').sub continuous_const

theorem resolventZero (r : ℝ) : resolventLog r 0 = 0 := by simp [resolventLog]

theorem resolventBound (h : 0 < r) {x : ℝ} (a : 0 ≤ x) :
    0 ≤ r * resolventLog r x ∧ r * resolventLog r x ≤ x := by
  rw [resolventLog,max_eq_right a]
  have p := add_pos_of_nonneg_of_pos a h
  refine ⟨mul_nonneg h.le (sub_nonneg.mpr (Real.log_le_log h (by linarith))),?_⟩
  rw [← Real.log_div p.ne' h.ne']
  have e := Real.log_le_sub_one_of_pos (div_pos p h)
  apply le_trans (mul_le_mul_of_nonneg_left e h.le)
  rw [mul_sub,mul_div_cancel₀ _ h.ne',mul_one,add_sub_cancel_right]

variable {A : H →L[ℂ] H} {b : HilbertBasis ℕ ℂ H}
def errorOp (A : H →L[ℂ] H) (r : ℝ) := r • cfc (resolventLog r) A

theorem errorOrder (a : 0 ≤ A) (h : 0 < r) :
    0 ≤ errorOp A r ∧ errorOp A r ≤ A := by
  have sa := ((nonneg_iff_isPositive _).mp a).isSelfAdjoint
  rw [errorOp,← cfc_smul r _ _ (resolventCont h).continuousOn]
  refine ⟨cfc_nonneg (fun _ u => (resolventBound h (spectrum_nonneg_of_nonneg a u)).1),?_⟩
  conv_rhs => rw [← cfc_id' ℝ A sa]
  exact (cfc_le_iff _ _ _ ((resolventCont h).const_smul r).continuousOn
    continuous_id.continuousOn sa).mpr fun _ u =>
      (resolventBound h (spectrum_nonneg_of_nonneg a u)).2

theorem errorNorm [Nontrivial H] (a : 0 ≤ A) (h : 0 < r) :
    ‖errorOp A r‖ ≤ r * resolventLog r ‖A‖ := by
  rw [errorOp,norm_smul,Real.norm_eq_abs,abs_of_pos h]
  apply mul_le_mul_of_nonneg_left _ h.le
  apply norm_cfc_le (nonneg_of_mul_nonneg_right (resolventBound h (norm_nonneg A)).1 h)
  intro x u
  have w := spectrum_nonneg_of_nonneg a u
  have d := spectrum.norm_le_norm_of_mem u
  rw [Real.norm_eq_abs,abs_of_nonneg w] at d
  have k := nonneg_of_mul_nonneg_right (resolventBound h w).1 h
  rw [Real.norm_eq_abs,abs_of_nonneg k,resolventLog,resolventLog,max_eq_right w,
    max_eq_right (norm_nonneg _)]
  exact sub_le_sub (Real.log_le_log (by positivity) (by linarith)) le_rfl

theorem evalPos {T : H →L[ℂ] H} (a : 0 ≤ T) (x : H) :
    0 ≤ (⟪x,T x⟫_ℂ).re :=
  (Complex.nonneg_iff.mp (((nonneg_iff_isPositive _).mp a).inner_nonneg_right x)).1

theorem evalMono {T B : H →L[ℂ] H} (a : T ≤ B) (x : H) :
    (⟪x,T x⟫_ℂ).re ≤ (⟪x,B x⟫_ℂ).re := by
  have t := evalPos (sub_nonneg.mpr a) x
  rwa [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,sub_nonneg] at t

omit [CompleteSpace H] in
theorem dominatedTrace {ι : Type} {l : Filter ι} {F : ι → H →L[ℂ] H} {T : H →L[ℂ] H}
    (s : Summable (fun i => (⟪b i,A (b i)⟫_ℂ).re)) (t : Tendsto F l (𝓝 T))
    (k : ∀ᶠ u in l, ∀ i, 0 ≤ (⟪b i,F u (b i)⟫_ℂ).re ∧
      (⟪b i,F u (b i)⟫_ℂ).re ≤ (⟪b i,A (b i)⟫_ℂ).re) :
    Tendsto (fun u => diagTrace b (F u)) l (𝓝 (diagTrace b T)) := by
  apply tendsto_tsum_of_dominated_convergence s
  · intro i
    exact (show Continuous (fun M : H →L[ℂ] H => (⟪b i,M (b i)⟫_ℂ).re) by fun_prop).continuousAt.tendsto.comp t
  · exact k.mono fun u h i => by rw [Real.norm_eq_abs,abs_of_nonneg (h i).1];exact (h i).2

theorem errorVanish (a : 0 ≤ A) (s : Summable (fun i => (⟪b i,A (b i)⟫_ℂ).re)) :
    Tendsto (fun r => diagTrace b (errorOp A r)) (𝓝[>] 0) (𝓝 0) := by
  haveI : Nontrivial H := ⟨b 0,0,b.orthonormal.ne_zero 0⟩
  have t : Tendsto (errorOp A) (𝓝[>] 0) (𝓝 0) := by
    by_cases z : A = 0
    · subst A
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun r => by simp [errorOp,resolventZero]
    have l : Tendsto (fun r => r * resolventLog r ‖A‖) (𝓝[>] 0) (𝓝 0) := by
      have u : ContinuousAt (fun r => r * Real.log (‖A‖+r) - r * Real.log r) 0 :=
        (continuousAt_id.mul ((continuousAt_const.add continuousAt_id).log
          (by simp [z]))).sub Real.continuous_mul_log.continuousAt
      simpa [resolventLog,max_eq_right (norm_nonneg A),mul_sub] using
        (u.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).mono fun _ h => errorNorm a h) l
  have d := dominatedTrace s t ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).mono fun _ h i =>
    ⟨evalPos (errorOrder a h).1 _,evalMono (errorOrder a h).2 _⟩)
  simpa [diagTrace] using d

end SignalRead.Extension
