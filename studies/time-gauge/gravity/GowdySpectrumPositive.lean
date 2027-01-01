import GowdySpectrumSelfAdjoint

/-!
# A strictly positive frequency in every mode

At each area the bare quadratic form has determinant `k²/4`.
The triangle inequality applied to the pair coefficient and `k/2`
bounds the frequency of the *integrated* form from below by
`(t-a) k/2`. This estimate is uniform over the infinite tower.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048


variable {k s a t : ℝ}

theorem support_bound (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (u v : ℝ) :
    u * (k/2) + v * ‖(Renorm.raw k s t).pair‖ ≤ Real.sqrt (u^2+v^2) * (Renorm.raw k s t).mean := by
  have hμ : 0 < (Renorm.raw k s t).mean := (half_pos hk).trans_le (raw_mean_pos hk hs ht).1
  have he := raw_pair_sq hk hs ht
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hμ.le)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have e : (u * (k/2) + v * ‖(Renorm.raw k s t).pair‖)^2 +
      (u * ‖(Renorm.raw k s t).pair‖ - v * (k/2))^2 =
      (u^2+v^2) * (Renorm.raw k s t).mean^2 := by
    linear_combination (u^2+v^2) * he
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans e.le

theorem integrated_frequency (hk : 0 < k) (hs : 0 < s) (ha : 0 < a) (hat : a < t) :
    (t-a) * (k/2) ≤ frequency (integrated k s a t) := by
  have ht := ha.trans hat
  let u := (t-a)*(k/2)
  let v := ‖(integrated k s a t).pair‖
  let q := Real.sqrt (u^2+v^2)
  have hu : 0 < u := mul_pos (sub_pos.mpr hat) (half_pos hk)
  have hq : 0 < q := by unfold q; positivity
  have hv : v ≤ ∫ x in a..t, ‖(Renorm.raw k s x).pair‖ := by
    unfold v
    rw [integrated_pair hk s ha ht]
    exact intervalIntegral.norm_integral_le_integral_norm hat.le
  have h := intervalIntegral.integral_mono_on (f := fun x => u * (k/2) + v * ‖(Renorm.raw k s x).pair‖)
    (g := fun x => q * (Renorm.raw k s x).mean) hat.le
    (IntervalIntegrable.add intervalIntegrable_const ((pair_integrable hk s ha ht).norm.const_mul v))
    ((mean_integrable hk s ha ht).const_mul q)
    (fun x hx => support_bound hk hs (ha.trans_le hx.1) u v)
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((pair_integrable hk s ha ht).norm.const_mul v),intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    ← integrated_mean hk s ha ht] at h
  have hh : q ≤ (integrated k s a t).mean := by
    apply (mul_le_mul_iff_right₀ hq).mp
    have e : q*q = u^2+v^2 := Real.mul_self_sqrt (by positivity)
    rw [e]
    refine le_trans ?_ h
    have ee : (t-a) * (u*(k/2)) = u^2 := by unfold u; ring
    rw [ee,sq v]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have e : q^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  apply Real.le_sqrt_of_sq_le
  change u^2 ≤ (integrated k s a t).mean^2 - v^2
  linarith [pow_le_pow_left₀ hq.le hh 2]

structure Strict (A : Prescription) : Prop extends Forward A where
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ frequency (A.F i)

theorem strict (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t) :
    Strict (accumulated hs ha ht) where
  toForward := forward hs ha ht hat
  gap := by
    refine ⟨(t-a)*(1/2),mul_pos (sub_pos.mpr hat) (by norm_num),fun i => ?_⟩
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (freq_ge i)
      (by norm_num : (0:ℝ) ≤ 2)) (sub_nonneg.mpr hat.le)).trans
        (integrated_frequency (freq_pos i) hs ha hat)

theorem Strict.pos_freq {A : Prescription} (h : Strict A) (i : ℕ) : 0 < frequency (A.F i) := by
  obtain ⟨δ,hδ,he⟩ := h.gap
  exact hδ.trans_le (he i)

#print axioms integrated_frequency
#print axioms strict
end ADM.Gowdy.Operator.Spectrum
