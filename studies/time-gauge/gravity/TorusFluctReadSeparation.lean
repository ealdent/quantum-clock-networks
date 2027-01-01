import TorusFluctReadLipschitz

/-! # Uniform inverse Lipschitz estimates on the whole interval -/
noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter Set
open scoped Topology Uniformity ComplexConjugate
set_option maxHeartbeats 500000
variable {a T h t s ε δ : ℝ} {R : Family}

theorem gain_on_interval {f : ℝ → ℝ} {m : ℝ}
    (hd : ∀ r : ℝ, |r| ≤ T → ∃ z : ℝ, HasDerivAt f z r ∧ m ≤ |z|)
    (hs : |s| ≤ T) (ht : |t| ≤ T) :
    m * |t-s| ≤ |f t - f s| := by
  have step {x y : ℝ} (hx : |x| ≤ T) (hy : |y| ≤ T) (hxy : x < y) :
      m * |y-x| ≤ |f y - f x| := by
    have h (r : ℝ) (hr : r ∈ Icc x y) : |r| ≤ T :=
      abs_le.mpr ⟨(abs_le.mp hx).1.trans hr.1,hr.2.trans (abs_le.mp hy).2⟩
    have hd' (r : ℝ) (hr : r ∈ Icc x y) : DifferentiableAt ℝ f r := by
      obtain ⟨_,hp,_⟩ := hd r (h r hr)
      exact hp.differentiableAt
    obtain ⟨r,hr,he⟩ := exists_deriv_eq_slope f hxy
      (fun u hu => (hd' u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd' u (Ioo_subset_Icc_self hu)).differentiableWithinAt)
    obtain ⟨z,hz,hb⟩ := hd r (h _ (Ioo_subset_Icc_self hr))
    rw [← hz.deriv,he,abs_div,le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy.ne'))] at hb
    exact hb
  rcases lt_trichotomy s t with h|h|h
  · exact step hs ht h
  · simp [h]
  rw [abs_sub_comm t,abs_sub_comm (f t)]
  exact step ht hs h

theorem Approx.signal_separation (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      minRate a T * |t-s| ≤ |signal R h t - signal R h s| := by
  filter_upwards [H.derivative_floor ha] with h hd s t hs ht
  exact gain_on_interval hd hs ht

def resolution (a T : ℝ) := minRate a T / recoverCap (floorP a T)

theorem resolution_pos (ha : a ≠ 0) (T : ℝ) : 0 < resolution a T :=
  div_pos (minRate_pos ha T) (recoverCap_pos (floorP_pos a T))

theorem Approx.pair_gain (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      resolution a T * |t-s| ≤ dist (readPair R h t) (readPair R h s) := by
  filter_upwards [H.signal_separation ha,H.denominator,self_mem_nhdsWithin] with h h₁ hd hh s t hs ht
  have hc := recoverCap_pos (floorP_pos a T)
  rw [resolution,div_mul_eq_mul_div,div_le_iff₀' hc]
  exact (h₁ s t hs ht).trans (recover_lipschitz (floorP_pos a T) (hd t ht) (hd s hs)
    (H.pair_cap hh ht).1 (H.pair_cap hh hs).1 (H.pair_cap hh hs).2)

theorem Approx.vector_separation (H : Approx a T R) (ha : a ≠ 0) :
    ∃ C > (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s t : ℝ, |s| ≤ T → |t| ≤ T →
      C * |t-s| ≤ max |(R h 0 0 t).re - (R h 0 0 s).re|
        |(R h 0 1 t).im - (R h 0 1 s).im| := by
  refine ⟨resolution a T,resolution_pos ha T,?_⟩
  filter_upwards [H.pair_gain ha] with h hp s t hs ht
  specialize hp s t hs ht
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq] at hp
  exact hp

theorem Approx.pair_injective (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, InjOn (readPair R h) (Icc (-T) T) := by
  filter_upwards [H.pair_gain ha] with h h₁ s hs t ht he
  specialize h₁ s t (abs_le.mpr hs) (abs_le.mpr ht)
  rw [he,dist_self] at h₁
  by_contra hne
  exact (not_lt.mpr h₁) (mul_pos (resolution_pos ha T)
    (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))))

#print axioms Approx.signal_separation
#print axioms Approx.pair_gain
#print axioms Approx.vector_separation
#print axioms Approx.pair_injective

end ADM.Quantum.Osgood.Fluct
