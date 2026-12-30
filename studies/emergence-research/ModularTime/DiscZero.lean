import ModularTime.DiscLift

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

def rim := {z : ℂ | ‖z‖ = 1}
theorem rim_sub : rim ⊆ disc := fun _ a => member.mpr (le_of_eq a)
theorem compact_rim : IsCompact rim :=
  compact_disc.of_isClosed_subset (isClosed_eq continuous_norm continuous_const) rim_sub

theorem rises {z : ℂ} (a : z ∈ rim) {L : ℂ → ℂ} (c : ContinuousOn L disc) :
    ∃ x ∈ rim, ∃ t : ℝ, 0 < t ∧ t < Real.pi ∧ x = z*Complex.exp (t*Complex.I) ∧
      ‖L x-L z‖ < Real.pi := by
  let U (t : ℝ) := z*Complex.exp (t*Complex.I)
  have R (t : ℝ) : U t ∈ rim := by
    change ‖U t‖ = 1
    unfold U
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
    exact a
  have e : U 0 = z := by simp [U]
  have h : ContinuousAt (L ∘ U) 0 := by
    have b : ContinuousOn (L ∘ U) univ :=
      c.comp (by unfold U;fun_prop) (fun t _ => rim_sub (R t))
    exact (continuousOn_univ.mp b).continuousAt
  obtain ⟨d,w,r⟩ := Metric.continuousAt_iff.mp h _ Real.pi_pos
  obtain ⟨t,l,b⟩ := exists_between (lt_min w Real.pi_pos)
  refine ⟨U t,R t,t,l,(lt_min_iff.mp b).2,rfl,?_⟩
  have v := r (show dist t 0 < d by simpa [Real.dist_eq,abs_of_pos l] using (lt_min_iff.mp b).1)
  simpa only [Function.comp_apply,e,dist_eq_norm] using v

/-- The planar no-retraction step, with a fixed nonzero multiplier on the rim. -/
theorem disc_zero {f : ℂ → ℂ} (c : ContinuousOn f disc) {b : ℂ} (p : b ≠ 0)
    (m : ∀ z ∈ rim, f z = b*z) : ∃ z, ‖z‖ < 1 ∧ f z = 0 := by
  by_contra! r
  have nz (z : ℂ) (a : z ∈ disc) : f z ≠ 0 := by
    rcases (member.mp a).eq_or_lt with h|h
    · rw [m z h]
      exact mul_ne_zero p (norm_ne_zero_iff.mp (by rw [h];norm_num))
    exact r z h
  obtain ⟨L,h,v⟩ := logarithm c nz
  obtain ⟨z,a,g⟩ := compact_rim.exists_isMaxOn
    (Set.nonempty_of_mem (show (1:ℂ) ∈ rim by simp [rim])) (show ContinuousOn (fun v => (L v).im) rim from
      Complex.continuous_im.comp_continuousOn (h.mono rim_sub))
  obtain ⟨x,w,t,u,l,q,j⟩ := rises a h
  have B : Complex.exp (L x-L z) = Complex.exp (t*Complex.I) := by
    rw [Complex.exp_sub,v _ (rim_sub w),v _ (rim_sub a),m _ w,m _ a,q,← mul_assoc,
      mul_div_cancel_left₀]
    exact mul_ne_zero p (norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from a];norm_num))
  have D := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt j)
  have S : ((t:ℂ)*Complex.I).im = t := by simp
  have E := Complex.exp_inj_of_neg_pi_lt_of_le_pi D.1 D.2.le (by linarith) (by linarith) B
  have J : (L x).im ≤ (L z).im := g w
  rw [← E,Complex.sub_im] at S
  linarith

end ModularTime.Comparison.Noise
end
