import GravConditionalDerivative

/-! # The conditional energy is the full self-adjoint multiplier -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

variable {k : ℝ} {v w u y : Weighted}

theorem Energy.symmetric (h : Energy k v w) (g : Energy k u y) : ⟪u,w⟫_ℂ = ⟪y,v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,g] with z e d
  rw [e,d,RCLike.inner_apply,RCLike.inner_apply,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  ring

theorem energy_domain_dense (k : ℝ) : Dense {v : Weighted | ∃ w, Energy k v w} := by
  intro v
  apply closure_mono _ (WJ_dense v)
  rintro _ ⟨p,rfl⟩
  exact ⟨_,energy_poly k p⟩

private theorem onto (k : ℝ) (a : ℂ) (ha : a.re = 0) (ha2 : a*a = -1) (v : Weighted) :
    ∃ u y, Energy k u y ∧ u + a • y = v := by
  let d := fun z : ℝ => 1 + a * ((k:ℂ)*z)
  have hre (z : ℝ) : (d z).re = 1 := by simp [d,ha]
  have hd (z : ℝ) : 1 ≤ ‖d z‖ := by
    simpa only [hre,abs_one] using Complex.abs_re_le_norm (d z)
  have hn (z : ℝ) : d z ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le (hd z))
  have hc : Continuous (fun z : ℝ => (d z)⁻¹) := by
    exact (show Continuous d by unfold d; fun_prop).inv₀ hn
  have hm : MemLp (fun z => (d z)⁻¹ * v z) 2 μ := by
    apply (Lp.memLp v).mono (hc.aestronglyMeasurable.mul (Lp.memLp v).1)
    filter_upwards with z
    rw [Pi.mul_apply,norm_mul,norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hd z))
  let x : Weighted := hm.toLp _
  have hx : ⇑x =ᵐ[μ] fun z => (d z)⁻¹ * v z := hm.coeFn_toLp
  refine ⟨x,(-a) • (v-x),?_,?_⟩
  · filter_upwards [hx,Lp.coeFn_smul (-a) (v-x),Lp.coeFn_sub v x] with z e b c
    have eq : d z * x z = v z := by rw [e,mul_inv_cancel_left₀ (hn z)]
    rw [b,Pi.smul_apply,c,Pi.sub_apply,smul_eq_mul,← eq]
    unfold d
    linear_combination -((k:ℂ) * z * x z) * ha2
  · rw [smul_smul,mul_neg,ha2,neg_neg,one_smul,add_sub_cancel]

theorem energy_selfadjoint (k : ℝ) (v w : Weighted) :
    Energy k v w ↔ ∀ x y, Energy k x y → ⟪x,w⟫_ℂ = ⟪y,v⟫_ℂ := by
  refine ⟨fun h _ _ g => h.symmetric g,fun h => ?_⟩
  obtain ⟨a,b,hab,he⟩ := onto k Complex.I Complex.I_re Complex.I_mul_I (v + Complex.I • w)
  have hv : v-a = -Complex.I • (w-b) := by
    rw [neg_smul,smul_sub,neg_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ a]; exact he.symm)
  have hw : w-b = 0 := by
    obtain ⟨x,y,hxy,hz⟩ := onto k (-Complex.I) (by simp) (by rw [neg_mul_neg,Complex.I_mul_I]) (w-b)
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    have e : ⟪x,w-b⟫_ℂ = ⟪y,v-a⟫_ℂ := by
      rw [inner_sub_right,inner_sub_right,h _ _ hxy,hab.symmetric hxy]
    conv_lhs => lhs; rw [← hz]
    rw [inner_add_left,inner_smul_left,e,hv,inner_smul_right,map_neg,Complex.conj_I,
      neg_neg,neg_mul,neg_add_cancel]
  rw [hw,smul_zero] at hv
  rw [sub_eq_zero.mp hv,sub_eq_zero.mp hw]
  exact hab

theorem energy_generator (k : ℝ) (v w : Weighted) :
    Energy k v w ↔ HasDerivAt (fun s => rotate (k*s) v) ((-Complex.I) • w) 0 := by
  refine ⟨fun h => by simpa only [mul_zero,rotate_zero] using strong_derivative h 0,fun h => ?_⟩
  apply (energy_selfadjoint k v w).mpr
  intro x y g
  have gy := strong_derivative g 0
  rw [mul_zero,rotate_zero] at gy
  have e := gy.inner ℂ h
  simp only [LinearIsometryEquiv.inner_map_map,mul_zero,rotate_zero] at e
  have k' := e.unique (hasDerivAt_const (0:ℝ) ⟪x,v⟫_ℂ)
  rw [inner_smul_left,inner_smul_right,map_neg,Complex.conj_I,neg_neg] at k'
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination -k'

#print axioms energy_domain_dense
#print axioms energy_selfadjoint
#print axioms energy_generator
end ADM.Quantum.GravJoint.Conditional
