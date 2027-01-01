import TorusSharpLaunchBase

/-! # Simultaneous sharp position and momentum on one projected coherent slot -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral ket law matrix coeff momentum analyze)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000


variable {i : Fin 5} {z : ℂ} {x y : ↥neutral}

private theorem ket_test (μ : Occ) (x : ↥neutral) :
    ⟪j (e μ),x⟫_ℂ = x.val μ.val := by
  rw [j_e]
  exact AntiWick.basis_left μ.val x.val

private theorem weak_raise (he : EigenSlot i z x) (w : D) :
    ⟪j (raise i w),x⟫_ℂ = z * ⟪j w,x⟫_ℂ := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,inner_add_left,hp,hq,mul_add]
  | single μ a =>
    rw [single_eq,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left,
      raise_e,map_smul,inner_smul_left,conj_amp,ket_test,ket_test,he]
    ring

private theorem weak_lower (hy : ∀ μ : AllOcc,
    y.val μ = amp (μ.count (mode i)) * x.val (μ.erase (mode i))) (w : D) :
    ⟪j (lower i w),x⟫_ℂ = ⟪j w,y⟫_ℂ := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,inner_add_left,hp,hq]
  | single μ a =>
    rw [single_eq,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_left,
      lower_e,map_smul,inner_smul_left,conj_amp,ket_test,ket_test,hy]
    rfl

theorem EigenSlot.centered (he : EigenSlot i z x) (hx : ‖x‖ = 1)
    (hy : ∀ μ : AllOcc, y.val μ = amp (μ.count (mode i)) * x.val (μ.erase (mode i)))
    (hn : ‖y‖^2 = 1 + ‖z‖^2) :
    ‖y - conj z • x‖ = 1 ∧ ⟪x,y - conj z • x⟫_ℂ = 0 := by
  have hg := he.overlap hx hy
  constructor
  · have h : ‖y - conj z • x‖^2 = 1 := by
      rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),norm_smul,hx,mul_one,Complex.norm_conj,
        inner_smul_left,starRingEnd_self_apply,hg,hn,RCLike.re_to_complex,
        Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
      ring
    exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (y - conj z • x)])
  · rw [inner_sub_right,inner_smul_right,hg,inner_self_eq_norm_sq_to_K,hx,
      RCLike.ofReal_one,one_pow,mul_one,sub_self]

/-- Both closed operators act with a common orthogonal unit fluctuation,
including arbitrary spectator occupations in the translation-neutral state. -/
theorem EigenSlot.launch (he : EigenSlot i z x) (hx : ‖x‖ = 1) (h : ℝ) :
    ∃ v : ↥neutral, ‖v‖ = 1 ∧ ⟪x,v⟫_ℂ = 0 ∧
      (x,(z.re:ℂ) • x + (1/2:ℂ) • v) ∈ graph (Q i) ∧
      (x,((2*h*z.im:ℝ):ℂ) • x + (Complex.I * (h:ℂ)) • v) ∈ graph (P h i) := by
  obtain ⟨y,hn,hy⟩ := he.creator hx
  obtain ⟨hv,hxv⟩ := he.centered hx hy hn
  refine ⟨_,hv,hxv,(graph_iff (Q_sym i) (Q_maximal i)).mpr ?_,
    (graph_iff (P_sym h i) (P_maximal h i)).mpr ?_⟩
  · intro w
    simp only [Q,LinearMap.smul_apply,LinearMap.add_apply,map_smul,map_add,
      inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,inner_sub_right,
      weak_lower hy,weak_raise he,map_div₀,map_one,map_ofNat]
    have e := Complex.add_conj z
    push_cast at e
    linear_combination ⟪j w,x⟫_ℂ / 2 * e
  · intro w
    simp only [P,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,
      inner_smul_left,inner_smul_right,inner_add_right,inner_sub_left,inner_sub_right,
      weak_lower hy,weak_raise he,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal,
      neg_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have e := Complex.sub_conj z
    push_cast at e
    linear_combination -Complex.I * (h:ℂ) * ⟪j w,x⟫_ℂ * e -
      2 * (h:ℂ) * (z.im:ℂ) * ⟪j w,x⟫_ℂ * Complex.I_sq

theorem EigenSlot.rms (he : EigenSlot i z x) (hx : ‖x‖ = 1) (h : ℝ) :
    ∃ q p : ↥neutral, (x,q) ∈ graph (Q i) ∧ (x,p) ∈ graph (P h i) ∧
      ‖q - (z.re:ℂ) • x‖ = 1/2 ∧ ‖p - ((2*h*z.im:ℝ):ℂ) • x‖ = |h| := by
  obtain ⟨v,hv,_,hq,hp⟩ := he.launch hx h
  refine ⟨_,_,hq,hp,?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul,hv,mul_one,norm_div,norm_one,Complex.norm_ofNat]
  · rw [add_sub_cancel_left,norm_smul,hv,mul_one,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]

#print axioms EigenSlot.centered
#print axioms EigenSlot.launch
#print axioms EigenSlot.rms
end ADM.Quantum.Sharp.Free
