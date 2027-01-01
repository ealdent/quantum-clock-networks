import TorusSharpFlow

/-! # Exact Ehrenfest derivative and two-sided propagation of a centered error -/
noncomputable section
namespace ADM.Quantum.Sharp
open Set
open scoped InnerProductSpace
attribute [local instance] TorusUnitary.Path.realE
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : TorusUnitary.Path E) (κ s : ℝ) {Y Z : ℝ → E}

/-- The homogeneous terms cancel by skew adjointness. No continuity of Z is used. -/
theorem ehrenfest (x : E)
    (hd : ∀ r, HasDerivAt Y (A.generator κ r (Y r) + Z r) r) (t : ℝ) :
    HasDerivAt (fun r => ⟪A.U κ s r x,Y r⟫_ℂ) ⟪A.U κ s t x,Z t⟫_ℂ t := by
  have h := (A.U_solves κ s x t (mem_univ _)).inner ℂ (hd t)
  rwa [inner_add_right,add_right_comm,A.generator_skew,zero_add] at h

/-- Transport to any fixed time removes the generator from the inhomogeneous equation. -/
theorem forced_pull (hd : ∀ r, HasDerivAt Y (A.generator κ r (Y r) + Z r) r)
    (t : ℝ) : HasDerivAt (fun r => A.U κ r s (Y r)) (A.U κ t s (Z t)) t := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have h := (L.hasFDerivAt.comp_hasDerivAt t (A.U_reverse_derivative κ t s)).clm_apply (hd t)
  change HasDerivAt (fun r => A.U κ r s (Y r))
    (-(A.U κ t s (A.generator κ t (Y t))) +
      A.U κ t s (A.generator κ t (Y t) + Z t)) t at h
  rwa [map_add,neg_add_cancel_left] at h

/-- The usual Duhamel formula with an oriented integral, valid for every pair of times. -/
theorem forced_duhamel (hd : ∀ r, HasDerivAt Y (A.generator κ r (Y r) + Z r) r)
    (hc : Continuous Z) (t : ℝ) :
    Y t = A.U κ s t (Y s) + ∫ r in s..t, A.U κ r t (Z r) := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun r => A.U κ r t (Y r)) (f':=fun r => A.U κ r t (Z r))
    (fun r _ => forced_pull A κ t hd r)
    (((A.U_reverse_continuous κ t).clm_apply hc).intervalIntegrable s t)
  simp only [hi,A.U_self,ContinuousLinearMap.one_apply,add_sub_cancel]

theorem ehrenfest_integral (x : E)
    (hd : ∀ r, HasDerivAt Y (A.generator κ r (Y r) + Z r) r)
    (hc : Continuous Z) (t : ℝ) :
    ⟪A.U κ s t x,Y t⟫_ℂ = ⟪x,Y s⟫_ℂ + ∫ r in s..t, ⟪A.U κ s r x,Z r⟫_ℂ := by
  have hx : Continuous (fun r => A.U κ s r x) :=
    (A.U_continuous κ s).clm_apply continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun r => ⟪A.U κ s r x,Y r⟫_ℂ) (f':=fun r => ⟪A.U κ s r x,Z r⟫_ℂ)
    (fun r _ => ehrenfest A κ s x hd r)
    ((hx.inner (𝕜:=ℂ) hc).intervalIntegrable s t)
  simp only [hi,A.U_self,ContinuousLinearMap.one_apply,add_sub_cancel]

/-- The centered error at t differs from the freely transported initial error by at
most elapsed time times the force error. The scalar comparison need only have a
derivative at each point of the closed segment, with no continuity condition on it. -/
theorem center_difference (x : E)
    (hd : ∀ r, HasDerivAt Y (A.generator κ r (Y r) + Z r) r)
    (f : ℝ → ℝ) (t b : ℝ)
    (hf : ∀ r ∈ uIcc s t, DifferentiableAt ℝ f r)
    (hb : ∀ r ∈ uIcc s t, ‖Z r - Complex.ofReal (deriv f r) • A.U κ s r x‖ ≤ b) :
    ‖Y t - Complex.ofReal (f t) • A.U κ s t x -
      A.U κ s t (Y s - Complex.ofReal (f s) • x)‖ ≤ |t-s| * b := by
  let g := fun r => A.U κ r t (Y r) - Complex.ofReal (f r) • A.U κ s t x
  have hg (r : ℝ) (hr : r ∈ uIcc s t) :
      HasDerivAt g (A.U κ r t (Z r - Complex.ofReal (deriv f r) • A.U κ s r x)) r := by
    rw [map_sub,map_smul,A.U_cocycle]
    exact (forced_pull A κ t hd r).sub ((hf r hr).hasDerivAt.ofReal_comp.smul_const _)
  have hbound (r : ℝ) (hr : r ∈ uIcc s t) : ‖deriv g r‖ ≤ b := by
    rw [(hg r hr).deriv,A.U_norm]
    exact hb r hr
  have he := (convex_Icc (s ⊓ t) (s ⊔ t)).norm_image_sub_le_of_norm_deriv_le
    (fun r hr => (hg r hr).differentiableAt) hbound left_mem_uIcc right_mem_uIcc
  rw [map_sub,map_smul]
  simpa only [g,A.U_self,ContinuousLinearMap.one_apply,Real.norm_eq_abs,mul_comm b] using he

theorem center_bound (x : E)
    (hd : ∀ r, HasDerivAt Y (A.generator κ r (Y r) + Z r) r)
    (f : ℝ → ℝ) (t b : ℝ)
    (hf : ∀ r ∈ uIcc s t, DifferentiableAt ℝ f r)
    (hb : ∀ r ∈ uIcc s t, ‖Z r - Complex.ofReal (deriv f r) • A.U κ s r x‖ ≤ b) :
    ‖Y t - Complex.ofReal (f t) • A.U κ s t x‖ ≤
      ‖Y s - Complex.ofReal (f s) • x‖ + |t-s| * b := by
  have he := center_difference A κ s x hd f t b hf hb
  refine (norm_le_norm_sub_add _ (A.U κ s t (Y s - Complex.ofReal (f s) • x))).trans ?_
  rw [A.U_norm,add_comm]
  exact add_le_add_left he _

#print axioms ehrenfest
#print axioms forced_pull
#print axioms forced_duhamel
#print axioms ehrenfest_integral
#print axioms center_difference
#print axioms center_bound

end ADM.Quantum.Sharp
