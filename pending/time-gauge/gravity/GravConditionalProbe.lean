import GravConditionalFlow

/-! # Exact coherent-reference probabilities and their inversion -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open HalfFock.Dilation (density measurable_density)

theorem transform (d : ℝ) :
    (∫ z, phase d z ∂μ) = (1 + Complex.I * d)⁻¹ := by
  let c : ℂ := -(1 + Complex.I * d)
  have hc : c.re < 0 := by simp [c]
  rw [μ,integral_withDensity_eq_integral_toReal_smul measurable_density
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ z : ℝ in Ioi 0, Complex.exp (c*z) := by
      apply integral_congr_ae
      filter_upwards with z
      rw [density,ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,
        Complex.ofReal_exp,phase,← Complex.exp_add]
      congr 1
      rw [Complex.ofReal_neg]
      unfold c
      ring
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi hc]
      simp only [c,Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq,one_div]

theorem overlap (r a : ℝ) : ⟪ray r,ray a⟫_ℂ = (1 + Complex.I * ((a-r:ℝ):ℂ))⁻¹ := by
  rw [L2.inner_def,← transform]
  apply integral_congr_ae
  filter_upwards [ray_ae r,ray_ae a] with z h e
  rw [h,e,RCLike.inner_apply,phase_conj,← phase_add,sub_eq_add_neg]

def reference (r : ℝ) : Weighted →L[ℂ] Weighted := Relational.project (ray r)

theorem reference_apply (r : ℝ) (v : Weighted) :
    reference r v = ⟪ray r,v⟫_ℂ • ray r := by
  rw [reference,Relational.project_at,ray_norm,one_pow,Complex.ofReal_one,div_one]

theorem reference_self (r : ℝ) : reference r (ray r) = ray r :=
  Relational.project_self _

theorem reference_idem (r : ℝ) (v : Weighted) : reference r (reference r v) = reference r v := by
  rw [reference_apply r v,map_smul,reference_self]

theorem reference_symmetric (r : ℝ) (v w : Weighted) :
    ⟪reference r v,w⟫_ℂ = ⟪v,reference r w⟫_ℂ := by
  rw [reference_apply,reference_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

def response (r a : ℝ) := (1+(a-r)^2)⁻¹

theorem born (r a : ℝ) : ‖reference r (ray a)‖^2 = response r a := by
  rw [reference_apply,norm_smul,ray_norm,mul_one,overlap,norm_inv,inv_pow,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [response,sq]

theorem response_positive (r a : ℝ) : 0 < response r a := by unfold response; positivity

theorem response_le (r a : ℝ) : response r a ≤ 1 := by
  unfold response
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (a-r)])

theorem response_same (r : ℝ) : response r r = 1 := by simp [response]

theorem response_strict {r a : ℝ} (h : r ≠ a) : response r a < 1 := by
  apply inv_lt_one_of_one_lt₀
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (sub_ne_zero.mpr h.symm))

theorem response_continuous (r : ℝ) : Continuous (response r) := by
  unfold response
  apply Continuous.inv₀ (by fun_prop)
  intro x
  positivity

/-- Two distinct offsets recover the signed product kτ. -/
theorem invert {r s : ℝ} (h : r ≠ s) (a : ℝ) :
    ((response r a)⁻¹ - (response s a)⁻¹ - r^2 + s^2) / (2*(s-r)) = a := by
  rw [response,response,inv_inv,inv_inv,div_eq_iff (mul_ne_zero (by norm_num)
    (sub_ne_zero.mpr h.symm))]
  ring

theorem separate {r s : ℝ} (h : r ≠ s) {a b : ℝ}
    (h₁ : response r a = response r b) (h₂ : response s a = response s b) : a = b := by
  calc
    a = _ := (invert h a).symm
    _ = b := by rw [h₁,h₂,invert h]

/-- A nonzero phase translation does not preserve even a single reference
projector. It changes a coherent measurement while preserving the θ law. -/
theorem reference_not_diagonal (r : ℝ) {a : ℝ} (ha : a ≠ 0) :
    reference r (rotate a (ray r)) ≠ rotate a (reference r (ray r)) := by
  intro h
  have k := congrArg (fun x : Weighted => ‖x‖^2) h
  dsimp only at k
  rw [rotate_ray,born,reference_self,LinearIsometryEquiv.norm_map,ray_norm,one_pow] at k
  exact (response_strict (r:=r) (a:=a+r) (by intro e; apply ha; linarith)).ne k

theorem distinct_rays {a b : ℝ} (h : a ≠ b) (z : ℂ) : ray a ≠ z • ray b := by
  intro hz
  have he : reference b (ray a) = ray a := by rw [hz,map_smul,reference_self]
  have hh := born b a
  rw [he,ray_norm,one_pow] at hh
  exact (response_strict h.symm).ne hh.symm

#print axioms overlap
#print axioms born
#print axioms invert
#print axioms separate
#print axioms reference_not_diagonal
#print axioms distinct_rays
end ADM.Quantum.GravJoint.Conditional
