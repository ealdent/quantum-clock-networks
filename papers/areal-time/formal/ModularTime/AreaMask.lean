import ModularTime.AreaMeter

/-! Sharp masking by power errors at the critical exponent. Gains in both
candidate preparations can move. Harmonic spacings change the exact price. -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Set
set_option maxHeartbeats 850000
variable {A B a b h l x y η : ℝ}

theorem interval_mask (hb : 1 ≤ B) (ha : B ≤ A) (hu : a ∈ Icc (0:ℝ) (1/2))
    (hv : b ∈ Icc (0:ℝ) (1/2)) (hg : A^2-B^2 ≤ 4*(a+b)) :
    ∃ u v : ℝ, u ∈ Icc (0:ℝ) a ∧ v ∈ Icc (0:ℝ) b ∧
      A*(1-u)*(1-v) = B*(1+u)*(1+v) := by
  have a0 := hu.1
  have b0 := hv.1
  have h₁ : 0 ≤ 1-a := by linarith [hu.2]
  have h₂ : 0 ≤ 1-b := by linarith [hv.2]
  have h₃ : ((1-a)*(1-b))^2 ≤ 1 :=
    pow_le_one₀ (mul_nonneg h₁ h₂) (mul_le_one₀ (by linarith) h₂ (by linarith))
  have h₄ : 1 ≤ B^2*(1+a*b) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hb) (le_add_of_nonneg_right (mul_nonneg a0 b0))
  have h₅ : A*(1-a)*(1-b) ≤ B*(1+a)*(1+b) := by
    apply le_of_sq_le_sq _ (by have := zero_lt_one.trans_le hb; positivity)
    have h₆ := mul_le_mul_of_nonneg_right hg (sq_nonneg ((1-a)*(1-b)))
    have h₇ := mul_le_mul_of_nonneg_left (h₃.trans h₄)
      (by positivity : (0:ℝ) ≤ 4*(a+b))
    linarith only [h₆,h₇]
  let f (t : ℝ) := B*(1+t*a)*(1+t*b)-A*(1-t*a)*(1-t*b)
  have hcont : ContinuousOn f (Icc 0 1) := by unfold f;fun_prop
  have h0 : f 0 ≤ 0 := by simpa [f] using sub_nonpos.mpr ha
  have h1 : 0 ≤ f 1 := by simpa [f] using sub_nonneg.mpr h₅
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hcont (show (0:ℝ) ∈ Icc _ _ from ⟨h0,h1⟩)
  refine ⟨t*a,t*b,⟨mul_nonneg ht.1 a0,mul_le_of_le_one_left a0 ht.2⟩,
    ⟨mul_nonneg ht.1 b0,mul_le_of_le_one_left b0 ht.2⟩,?_⟩
  exact (sub_eq_zero.mp he).symm

theorem pair_mask (hx : 0 ≤ x) (hxy : x ≤ y) (hl : 0 ≤ l) (hh : l ≤ h) (ht : h ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (1/2))
    (hd : (y-x)*(h^2-l^2) ≤ 16*η*(h^2+l^2)) :
    ∃ u v : ℝ, u ∈ Icc (0:ℝ) (η*h^2) ∧ v ∈ Icc (0:ℝ) (η*l^2) ∧
      freq h y * freq l x * (1-u)*(1-v) = freq h x * freq l y * (1+u)*(1+v) := by
  have hy := hx.trans hxy
  have a := one_le_mul_of_one_le_of_one_le (one h hy) (one l hx)
  have b := one_le_mul_of_one_le_of_one_le (one h hx) (one l hy)
  have he : (freq h y * freq l x)^2 - (freq h x * freq l y)^2 =
      (y-x)*(h^2-l^2)/4 := by
    rw [mul_pow,mul_pow,sq _ hx,sq _ hy,sq _ hx,sq _ hy];ring
  have hab : freq h x * freq l y ≤ freq h y * freq l x := by
    apply le_of_sq_le_sq _ (zero_le_one.trans a)
    apply sub_nonneg.mp
    rw [he];exact div_nonneg (mul_nonneg (sub_nonneg.mpr hxy)
      (sub_nonneg.mpr (pow_le_pow_left₀ hl hh 2))) (by norm_num)
  have cap {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) : η*z^2 ∈ Icc (0:ℝ) (1/2) :=
    ⟨mul_nonneg hη.1 (sq_nonneg z),(mul_le_of_le_one_right hη.1 (pow_le_one₀ hz hz')).trans hη.2⟩
  exact interval_mask b hab (cap (hl.trans hh) ht) (cap hl (hh.trans ht)) (by linarith only [he,hd])

theorem full_mask (hx : 0 ≤ x) (hxy : x ≤ y) (hh : h ∈ Icc (0:ℝ) 1)
    (hη : η ∈ Icc (0:ℝ) (1/2)) (hd : y-x ≤ 16*η) :
    ∃ u ∈ Icc (0:ℝ) (η*h^2), freq h y*(1-u) = freq h x*(1+u) := by
  obtain ⟨u,v,hu,hv,he⟩ := pair_mask hx hxy le_rfl hh.1 hh.2 hη (by
    simpa using mul_le_mul_of_nonneg_right hd (sq_nonneg h))
  have hv0 : v = 0 := le_antisymm (by simpa using hv.2) hv.1
  exact ⟨u,hu,by simpa [freq,hv0] using he⟩

theorem double_mask (hx : 0 ≤ x) (hxy : x ≤ y) (hh : h ∈ Icc (0:ℝ) 1)
    (hη : η ∈ Icc (0:ℝ) (1/2)) (hd : y-x ≤ 80*η/3) :
    ∃ u v : ℝ, u ∈ Icc (0:ℝ) (η*h^2) ∧ v ∈ Icc (0:ℝ) (η*(h/2)^2) ∧
      freq h y * freq (h/2) x * (1-u)*(1-v) =
      freq h x * freq (h/2) y * (1+u)*(1+v) :=
  pair_mask hx hxy (div_nonneg hh.1 (by norm_num)) (half_le_self hh.1) hh.2 hη
    (by linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg h)])

end ModularTime.Gowdy.Pair
