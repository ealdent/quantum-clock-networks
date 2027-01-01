import GravConditionalState

/-! # Product and ray tests on the entire normalized joint state -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160


private theorem two_samples {p : ℝ → Prop} (h : ∀ᵐ t ∂μ, p t) :
    ∃ t u, 0 < t ∧ t < u ∧ p t ∧ p u := by
  obtain ⟨t,ht,a⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (HalfFock.Dilation.law_interval (a:=0) (b:=1) le_rfl zero_lt_one).ne'
    (ae_restrict_of_ae h)
  obtain ⟨u,hu,b⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (HalfFock.Dilation.law_interval (a:=1) (b:=2) zero_le_one one_lt_two).ne'
    (ae_restrict_of_ae h)
  exact ⟨t,u,ht.1,ht.2.trans hu.1,a,b⟩

/-- A pure product vector exists precisely for the static preparation. -/
theorem product_iff (k : ℝ) : (∃ x y, state k = tensor x y) ↔ k = 0 := by
  constructor
  · rintro ⟨x,y,h⟩
    by_contra hk
    have he : ∀ᵐ t ∂μ, ray (k * clock t) = x t • y := by
      filter_upwards [state_ae k,tensor_ae x y] with t a b
      rw [← a,h,b]
    obtain ⟨t,u,ht,hu,a,b⟩ := two_samples he
    have hs : k * clock t ≠ k * clock u := by
      intro eq
      exact (clock_strict ht (ht.trans hu) hu).ne (mul_left_cancel₀ hk eq)
    have hn : x u ≠ 0 := by
      intro hz
      have g := ray_norm (k * clock u)
      rw [b,hz,zero_smul,norm_zero] at g
      exact zero_ne_one g
    apply distinct_rays hs (x t * (x u)⁻¹)
    rw [a,b,mul_smul,inv_smul_smul₀ hn]
  · rintro rfl
    exact ⟨_,_,state_zero.trans J_one⟩

theorem distinct_states {k l : ℝ} (h : k ≠ l) (c : ℂ) :
    state k ≠ c • state l := by
  intro he
  have hp : ∀ᵐ t ∂μ, ray (k * clock t) = c • ray (l * clock t) := by
    filter_upwards [state_ae k,state_ae l,Lp.coeFn_smul c (state l)] with t a b d
    rw [← a,he,d,Pi.smul_apply,b]
  obtain ⟨t,ht,a⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (HalfFock.Dilation.law_interval (a:=1) (b:=2) zero_le_one one_lt_two).ne'
    (ae_restrict_of_ae hp)
  have hn : 0 < clock t := div_pos (Real.log_pos ht.1) (by norm_num)
  exact distinct_rays (fun e => h (mul_right_cancel₀ hn.ne' e)) c a

#print axioms product_iff
#print axioms distinct_states
end ADM.Quantum.GravJoint.Conditional
