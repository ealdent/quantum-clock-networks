import GowdyVolumeUVSpinUV

/-! # Uniform time differences for the transformed spinor

On a compact time interval the vacuum bound offsets the large frequency
in the derivative of the second component. The mean value estimate then
controls increments between arbitrary times in the interval.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private theorem differences {w L U p A B D C : ℝ} {u v : ℝ → ℂ}
    (h : SmoothSystem w u v) (hdet : ∀ t, ‖u t‖^2 - ‖v t‖^2 = 1)
    (hp : 1 ≤ p) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hg : ∀ t ∈ Icc L U, |shearRate w t| ≤ A/p)
    (hw : ∀ t ∈ Icc L U, |w| * Real.exp t ≤ B*p)
    (hv : ∀ t ∈ Icc L U, ‖v t‖ ≤ D/p^2)
    (h₀ : 1+D ≤ C) (h₁ : A/4*D ≤ C) (h₂ : A/4*(1+D) + (B+A/2)*D ≤ C)
    (b : ℝ) (hb : b ∈ Icc L U) (c : ℝ) (hc : c ∈ Icc L U) :
    ‖u b‖ ≤ C ∧ ‖v b‖ ≤ C/p^2 ∧
    ‖u b - u c‖ ≤ C/p^2 * |b-c| ∧ ‖v b - v c‖ ≤ C/p * |b-c| := by
  have hp₀ := zero_lt_one.trans_le hp
  have n4 : ‖(4:ℂ)‖ = 4 := by
    simpa only [Complex.ofReal_ofNat] using Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)
  have n2 : ‖(2:ℂ)‖ = 2 := by
    simpa only [Complex.ofReal_ofNat] using Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)
  have hu (t) (ht : t ∈ Icc L U) : ‖u t‖ ≤ 1+D := by
    have he := (hv t ht).trans (div_le_self hd (one_le_pow₀ hp))
    nlinarith only [hdet t,norm_nonneg (v t),hd,he]
  have du (t) (ht : t ∈ Icc L U) :
      ‖Complex.I * (shearRate w t:ℂ) / 4 * v t‖ ≤ C/p^2 := by
    have he := (hg t ht).trans (div_le_self ha hp)
    rw [norm_mul,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,n4]
    calc
      _ ≤ A/4 * (D/p^2) := by have := hv t ht; gcongr
      _ = (A/4*D)/p^2 := by ring
      _ ≤ C/p^2 := by gcongr
  have dv (t) (ht : t ∈ Icc L U) :
      ‖-Complex.I * (shearRate w t:ℂ) / 4 * u t -
        Complex.I * ((w:ℂ)*(Real.exp t:ℂ) + (shearRate w t:ℂ)/2) * v t‖ ≤ C/p := by
    have he := hg t ht
    have hf := (he.trans (div_le_self ha hp)).trans (le_mul_of_one_le_right ha hp)
    have hm : ‖(w:ℂ)*(Real.exp t:ℂ) + (shearRate w t:ℂ)/2‖ ≤ B*p + A*p/2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),n2]
      exact add_le_add (hw t ht) (by gcongr)
    refine (norm_sub_le _ _).trans ?_
    have hx := hu t ht
    have hy := hv t ht
    rw [norm_mul,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,n4,norm_mul,norm_mul,Complex.norm_I,one_mul]
    calc
      _ ≤ A/p/4 * (1+D) + (B*p + A*p/2) * (D/p^2) := by
        gcongr
        exact (norm_nonneg _).trans hm
      _ = (A/4*(1+D) + (B+A/2)*D)/p := by field_simp
      _ ≤ C/p := by gcongr
  refine ⟨(hu b hb).trans h₀,(hv b hb).trans (by gcongr; linarith only [h₀]),?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (convex_Icc L U).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u) (f' := fun t => Complex.I * (shearRate w t:ℂ) / 4 * v t)
      (fun t _ => (h.du t).hasDerivWithinAt) du hc hb
  · rw [← Real.norm_eq_abs]
    exact (convex_Icc L U).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := v) (f' := fun t => -Complex.I * (shearRate w t:ℂ) / 4 * u t -
        Complex.I * ((w:ℂ)*(Real.exp t:ℂ) + (shearRate w t:ℂ)/2) * v t)
      (fun t _ => (h.dv t).hasDerivWithinAt) dv hc hb

/-- Uniform component and increment bounds with a single constant for all
sufficiently large harmonics, for any fixed nonzero scale momentum. -/
theorem spin_diff {k : ℝ} (hk : k ≠ 0) (a L U : ℝ) (hl : L ≤ a) (hu : a ≤ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ b ∈ Icc L U, ∀ c ∈ Icc L U,
      let u := fun t => (spin (omega k n) a t vacLabel.val).1
      let v := fun t => (spin (omega k n) a t vacLabel.val).2
      ‖u b‖ ≤ C ∧ ‖v b‖ ≤ C/((n:ℝ)+1)^2 ∧
      ‖u b - u c‖ ≤ C/((n:ℝ)+1)^2 * |b-c| ∧ ‖v b - v c‖ ≤ C/((n:ℝ)+1) * |b-c| := by
  obtain ⟨C₀,hC,hv⟩ := spin_uv a L U |k| hl hu
  let A := |k| * (Real.exp (-L) / (8 * Real.pi))
  let B := 8 * Real.pi * Real.exp U / |k|
  let D := C₀ * |k|^2
  let C := max (1+D) (max (A/4*D) (A/4*(1+D) + (B+A/2)*D))
  have hd : 0 ≤ D := by unfold D; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  have h₀ : 1+D ≤ C := le_max_left _ _
  have h₁ : A/4*D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : A/4*(1+D) + (B+A/2)*D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, (le_add_of_nonneg_right hd).trans h₀, ?_⟩
  filter_upwards [hv] with n hn
  have hp : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hg (t) (ht : t ∈ Icc L U) : |shearRate (omega k n) t| ≤ A/((n:ℝ)+1) := by
    rw [shearRate_omega,abs_mul,abs_of_pos (by positivity :
      0 < Real.exp (-t) / (8 * Real.pi * ((n:ℝ)+1)))]
    calc
      _ ≤ |k| * (Real.exp (-L) / (8 * Real.pi * ((n:ℝ)+1))) := by
        have := ht.1
        gcongr
      _ = A/((n:ℝ)+1) := by unfold A; rw [← div_div]; ring
  have hw (t) (ht : t ∈ Icc L U) : |omega k n| * Real.exp t ≤ B*((n:ℝ)+1) := by
    rw [omega,abs_div,abs_of_pos (by positivity : 0 < 8 * Real.pi * ((n:ℝ)+1))]
    calc
      _ ≤ 8 * Real.pi * ((n:ℝ)+1) / |k| * Real.exp U := by
        have := ht.2
        gcongr
      _ = B*((n:ℝ)+1) := by unfold B; ring
  exact differences (spin_evolves (omega_ne hk n) a vacLabel.val)
    (fun t => spin_det (omega k n) a t vacLabel) hp ha hd hg hw
    (hn hk le_rfl) h₀ h₁ h₂

#print axioms spin_diff

end ADM.Gowdy.VolumeUV
