import OscillatorProfileRigidity

/-! # A moving reference supplies a non-vacuum covariant section -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {σ₀ σ : R}

/-- A non-vacuum conditional state built from the reference half-density.
The reference is an independent argument of this function. -/
def excited (m c : ℝ) (σ₀ σ : R) : Space := state m c σ₀ σ (embed (field σ₀))

theorem excited_initial (m c : ℝ) (σ₀ : R) : excited m c σ₀ σ₀ = embed (field σ₀) :=
  state_self _ _ _ _

theorem excited_solution (m : ℝ) {c : ℝ} (hc : c ≠ 0) (σ₀ : R) :
    Solution m c (excited m c σ₀) := state_solution m hc σ₀ _

theorem excited_norm (m c : ℝ) (σ₀ σ : R) :
    ‖excited m c σ₀ σ‖ ^ 2 = avg (σ₀ * σ₀) := by
  rw [excited,state_norm,field_norm]
  rfl

theorem excited_ne (m c : ℝ) (h₀ : Positive σ₀) (σ : R) : excited m c σ₀ σ ≠ 0 := by
  intro e
  have p := avg_pos (σ₀ * σ₀) (fun x => by rw [map_mul]; exact mul_pos (h₀ x) (h₀ x))
  rw [← excited_norm m c σ₀ σ,e,norm_zero] at p
  simp at p

theorem excited_orthogonal (m c : ℝ) (σ₀ σ : R) :
    ⟪embed 1,excited m c σ₀ σ⟫_ℂ = 0 := by
  rw [excited,state_core,embed_inner,Fixed.core_vacuum]
  have e : field σ₀ = rise σ₀ 1 := by rw [rise_apply,mul_one,d_one,sub_zero]
  rw [e,rise_swap,d_one,map_zero,LinearMap.zero_apply]

theorem state_strong_pair (m c : ℝ) {F G : ℝ → R} {f g : R}
    (h : Variation F f) (k : Variation G g) (e : Positive (F 0)) (d : Positive (G 0))
    (ψ : Space) : ContinuousAt (fun t => state m c (F t) (G t) ψ) 0 :=
  evolve_strong m (variation_elapsed c h k e d).neg ψ

private theorem first_order {F : ℝ → Space} (h : ContinuousAt F 0) :
    HasDerivAt (fun t : ℝ => (t:ℂ) • F t) (F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_nhdsWithin_of_tendsto_nhds h.tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [zero_add,Complex.ofReal_zero,zero_smul,sub_zero,Complex.coe_smul,
    inv_smul_smul₀ (show t ≠ 0 from ht)]

/-- Infinitesimal spatial action on both half-densities simultaneously.
The initial excitation now transforms too, removing the residual term. -/
theorem excited_covariant (X : Vec R) (m c : ℝ) (h₀ : Positive σ₀) (h : Positive σ) :
    HasDerivAt (fun t : ℝ => excited m c (σ₀ + t • transport X σ₀)
      (σ + t • transport X σ))
      ((-Complex.I) • embed (D X (onCore m c σ₀ σ (field σ₀)))) 0 := by
  have e := state_covariant X m c h₀ h (field σ₀)
  have b := first_order (state_strong_pair m c (Variation.line σ₀ (transport X σ₀))
    (Variation.line σ (transport X σ)) (by simpa using h₀) (by simpa using h)
    (embed (field (transport X σ₀))))
  have d := e.add b
  simp only [zero_smul,add_zero,D_field,map_smul,smul_sub,smul_smul,
    neg_mul,Complex.I_mul_I,neg_neg,one_smul,sub_add_cancel] at d
  simp only [excited,field_add,field_smul,map_add,map_smul]
  exact d

/-- At the initial reading the relative-rate denominator cancels the
reference in the one-particle vector. -/
theorem excited_derivative (m c : ℝ) (h₀ : Positive σ₀) (r : R) :
    HasDerivAt (fun t : ℝ => excited m c σ₀ (σ₀ + t • r))
      ((-Complex.I / (c:ℂ) * m) • embed (field r)) 0 := by
  have d := state_derivative m c σ₀ h₀ r (field σ₀)
  have e : rate r σ₀ * σ₀ = r := by
    apply eval_ext
    intro x
    rw [map_mul,rate_eval _ h₀,div_mul_cancel₀ _ (h₀ x).ne']
  have n : number (rate r σ₀) (field σ₀) = field r := by
    rw [←mul_one (field σ₀),number_field,e,d_one,smul_zero,sub_zero,
      number_one,mul_zero,add_zero,mul_one]
  rw [onCore,elapsed_self,neg_zero,smul_zero,spin_zero,generator,
    LinearMap.smul_apply,n,map_smul,smul_smul] at d
  exact d

#print axioms excited_solution
#print axioms excited_ne
#print axioms excited_orthogonal
#print axioms excited_covariant
#print axioms excited_derivative
end ADM.Quantum.HalfFock.Oscillator.Profile
