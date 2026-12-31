import ModularTime.AreaMask

/-! A uniform first-order expansion of the actual ratio meter, allowing
a different error on the two relative power gains. -/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Set MeasureTheory
set_option maxHeartbeats 1200000
variable {r s a b u v M z : ℝ}

def affine (d z : ℝ) := (1-z) + z*(1-z)*d

theorem affine_integral (d : ℝ) :
    (∫ z : ℝ in (0:ℝ)..1, affine d z) = 1/2 + d/6 := by
  have aux : (∫ z : ℝ in (0:ℝ)..1, z*(1-z)) = 1/6 := by
    simp_rw [show ∀ z : ℝ, z*(1-z) = z^1-z^2 from fun z => by ring]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
    norm_num
  unfold affine
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_mul_const,aux,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const,integral_id]
  norm_num;ring

theorem mix_affine (h₁ : 1/2 ≤ u) (h₂ : 1/2 ≤ v)
    (ha : |u-1| ≤ M) (hb : |v-1| ≤ M) (hz : z ∈ Icc (0:ℝ) 1) :
    |u*(1-z)/(u*(1-z)+v*z) - affine (u-v) z| ≤ 2*M*|u-v| := by
  let c := u*(1-z)+v*z
  have p := hz.1
  have q := sub_nonneg.mpr hz.2
  have hc : 1/2 ≤ c := by
    unfold c
    linarith only [mul_le_mul_of_nonneg_right h₁ q,mul_le_mul_of_nonneg_right h₂ p]
  have hcm : |1-c| ≤ M := by
    obtain ⟨a₁,a₂⟩ := abs_le.mp ha
    obtain ⟨b₁,b₂⟩ := abs_le.mp hb
    unfold c;apply abs_le.mpr
    constructor <;> linarith only [mul_le_mul_of_nonneg_right a₁ q,
      mul_le_mul_of_nonneg_right a₂ q,mul_le_mul_of_nonneg_right b₁ p,
      mul_le_mul_of_nonneg_right b₂ p]
  have hcp : 0 < c := by linarith
  have he : u*(1-z)/c - affine (u-v) z = z*(1-z)*(1-c)*(u-v)/c := by
    unfold affine
    field_simp
    unfold c
    ring
  have hM := (abs_nonneg _).trans ha
  rw [he,abs_div,abs_of_pos hcp,div_le_iff₀ hcp,abs_mul,abs_mul,
    abs_of_nonneg (mul_nonneg p q)]
  have hl : z*(1-z) ≤ 1 := by nlinarith [hz.2]
  calc
    _ ≤ 1*M*|u-v| := by gcongr
    _ = 2*M*|u-v| *(1/2) := by ring
    _ ≤ _ := by gcongr

theorem avg_affine (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (h₁ : 1/2 ≤ r*b) (h₂ : 1/2 ≤ s*a)
    (hu : |r*b-1| ≤ M) (hv : |s*a-1| ≤ M) :
    |avg r s a b - (1/2+(r*b-s*a)/6)| ≤ 2*M*|r*b-s*a| := by
  have hi : IntervalIntegrable (affine (r*b-s*a)) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold affine;fun_prop) _ _
  rw [avg,← affine_integral,← intervalIntegral.integral_sub (integrable hr hs ha hb) hi,
    ← Real.norm_eq_abs]
  have aux (z : ℝ) (hz : z ∈ uIoc (0:ℝ) 1) :
      ‖mix r s a b z - affine (r*b-s*a) z‖ ≤ 2*M*|r*b-s*a| := by
    rw [uIoc_of_le zero_le_one] at hz
    rw [Real.norm_eq_abs,mix,odds,mul_right_comm r,mul_right_comm s]
    exact mix_affine h₁ h₂ hu hv ⟨hz.1.le,hz.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const aux

end ModularTime.Gowdy.Pair
