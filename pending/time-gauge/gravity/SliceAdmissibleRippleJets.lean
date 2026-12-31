import SliceAdmissibleRippleBase

/-! # Exact jets at the two marked sites -/
noncomputable section
namespace ADM.Slice.Endpoint.TwoSite.Ripple
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

theorem wave_deriv (x : X) (k : ℕ) (p v : X) (j : Fin 3) :
    fderiv ℝ (wave x k) p v j = Real.cos (2 * freq k * (p j - x j)) * v j := by
  have hd := (hasFDerivAt_apply (𝕜:=ℝ) j (wave x k p)).comp p
    ((wave_smooth x k).differentiable (by simp) p).hasFDerivAt
  have hc := ((((hasFDerivAt_apply (𝕜:=ℝ) j p).sub_const (x j)).const_mul
    (2 * freq k)).sin).const_mul (2 * freq k)⁻¹
  have he := congrArg (fun D : X →L[ℝ] ℝ => D v) (hd.unique hc)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul] at he
  have hk := freq_pos k
  rw [he]
  field_simp

theorem gate_deriv (x : X) (k : ℕ) (p v : X) :
    fderiv ℝ (gate x k) p v = 1/2 * (-Real.sin (freq k * (p 0 - x 0)) * (freq k * v 0)) := by
  have hd := ((((hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 3) p).sub_const (x 0)).const_mul
    (freq k)).cos.const_add 1).const_mul (1/2)
  exact congrArg (fun D : Cov => D v) hd.fderiv

theorem ripple_deriv (x : X) (k : ℕ) (U W : J) (p v : X) :
    fderiv ℝ (ripple x k U W) p v =
      (gate x k p • U (fderiv ℝ (wave x k) p v) +
        (fderiv ℝ (gate x k) p v) • U (wave x k p)) +
      ((1 - gate x k p) • W (fderiv ℝ (wave x k) p v) +
        (-(fderiv ℝ (gate x k) p v)) • W (wave x k p)) := by
  have ha := ((gate_smooth x k).differentiable (by simp) p).hasFDerivAt
  have hb := ((wave_smooth x k).differentiable (by simp) p).hasFDerivAt
  have hd := (ha.fun_smul (U.hasFDerivAt.comp p hb)).add
    ((ha.const_sub 1).fun_smul (W.hasFDerivAt.comp p hb))
  exact congrArg (fun D : J => D v) hd.fderiv

theorem jet_left (x : X) (k : ℕ) (U W : J) : jet (ripple x k U W) x = (0,U) := by
  have hs : wave x k x = 0 := by funext j; simp [wave]
  have hd (v : X) : fderiv ℝ (wave x k) x v = v := by funext j; simp [wave_deriv]
  have hg : gate x k x = 1 := by norm_num [gate]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => ?_)
  · simp [jet,ripple,hs]
  · change fderiv ℝ (ripple x k U W) x v = U v
    simp [ripple_deriv,hg,hs,hd]

theorem jet_right (x : X) (k : ℕ) (U W : J) :
    jet (ripple x k U W) (next x k) = (0,W) := by
  have ht : freq k * (next x k 0 - x 0) = Real.pi := by
    simp [next,TorusSpace.axis,mul_div_cancel₀ _ (freq_pos k).ne']
  have hr (j : Fin 3) : 2 * freq k * (next x k j - x j) =
      if 0 = j then 2 * Real.pi else 0 := by
    by_cases hj : 0 = j
    · subst j
      rw [if_pos rfl,mul_assoc,ht]
    · simp [next,TorusSpace.axis,hj]
  have hs : wave x k (next x k) = 0 := by
    funext j
    simp only [wave,hr]
    split <;> simp
  have hd (v : X) : fderiv ℝ (wave x k) (next x k) v = v := by
    funext j
    rw [wave_deriv,hr]
    split <;> simp
  have hg : gate x k (next x k) = 0 := by simp [gate,ht]
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun v => ?_)
  · simp [jet,ripple,hs]
  · change fderiv ℝ (ripple x k U W) (next x k) v = W v
    simp [ripple_deriv,hg,hs,hd]

#print axioms wave_deriv
#print axioms ripple_deriv
#print axioms jet_left
#print axioms jet_right
end ADM.Slice.Endpoint.TwoSite.Ripple
