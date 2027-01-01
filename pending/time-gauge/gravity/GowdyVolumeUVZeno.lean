import GowdyVolumeUVZenoLine
import GowdyVolumeUVZenoLocal

/-! # A linear error bound for the compressed product

The endpoint phases telescope. The error at each step is bounded
using the actual incoming amplitude, which the projection and
pointwise unitary bound by the initial amplitude.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVZeno
open History MeasureTheory Filter ArealWindow VolumeFlow
open ArealFourier (fourier tensor tensor_ae)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → ℝ → Product.Op (Kin E)} {Ω : E}
variable {d : ℝ → ℝ} {H : ℕ → ℝ} {L : ℝ → ℝ → ℂ} {K C : ℝ}
variable {m n : ℕ} {f : Weyl.H}

private theorem add_error {y z r s g : ℂ}
    (hC : 0 ≤ C) (hr : ‖r‖ = 1) (hz : ‖z‖ ≤ ‖g‖)
    (he : ‖y - r*z‖ ≤ C / (m:ℝ) * ‖z‖)
    (hi : ‖z - s*g‖ ≤ ((n:ℝ)*C/m) * ‖g‖) :
    ‖y - (r*s)*g‖ ≤ (((n+1:ℕ):ℝ)*C/m) * ‖g‖ := by
  calc
    ‖y - (r*s)*g‖ = ‖(y-r*z) + r*(z-s*g)‖ := by congr 1; ring
    _ ≤ ‖y-r*z‖ + ‖r*(z-s*g)‖ := norm_add_le _ _
    _ ≤ C / (m:ℝ) * ‖g‖ + ((n:ℝ)*C/m) * ‖g‖ := by
      rw [norm_mul, hr, one_mul]
      exact add_le_add (he.trans (mul_le_mul_of_nonneg_left hz
        (div_nonneg hC (Nat.cast_nonneg _)))) hi
    _ = _ := by rw [Nat.cast_succ]; ring

/-- A frequency-restricted estimate for any input envelope. The
endpoint phases need only have modulus one almost everywhere. -/
theorem compressed_error_band (hΩ : ‖Ω‖ = 1) (hC : 0 ≤ C)
    (hL : ∀ t, ∀ᵐ k : ℝ, ‖L t k‖ = 1)
    (hU : ∀ a b (x : Kin E), ∀ᵐ k : ℝ, ‖U a b x k‖ = ‖x k‖)
    (hstep : Step U Ω K C d H L) (hm : 0 < m) (hn : n ≤ m) (f : Weyl.H) :
    ∀ᵐ k : ℝ, |k| ≤ K →
      ‖⟪Ω,compressed U Ω m n (tensor f Ω) k⟫_ℂ - factor d H L m 0 ((n:ℝ)/m) k * f k‖ ≤
        ((n:ℝ)*C/m) * ‖f k‖ := by
  induction n with
  | zero =>
    rw [compressed]
    filter_upwards [tensor_ae f Ω, hL 0] with k ht h₀
    intro _
    rw [ht, project_inner hΩ, Nat.cast_zero, zero_div, factor_self d H m h₀,
      one_mul, sub_self, norm_zero, zero_mul, zero_div, zero_mul]
  | succ n ih =>
    obtain ⟨ha,hab,hb,hgap⟩ := partition hm hn
    let x := compressed U Ω m n (tensor f Ω)
    let a := (n:ℝ)/m
    let b := ((n+1:ℕ):ℝ)/m
    rw [compressed]
    filter_upwards [ih (n.le_succ.trans hn), hstep ha hab hb hm hgap x,
      P_ae Ω (U a b x), compressed_vacuum hΩ U m n f, amplitude_le hΩ hU m n f,
      hL a, hL b] with k hi hs hp hx hz h₁ h₂
    intro hk
    change ‖⟪Ω,P Ω (U a b x) k⟫_ℂ - factor d H L m 0 b k * f k‖ ≤ _
    rw [hp, project_inner hΩ, ← factor_comp d H m 0 a b k h₁]
    exact add_error hC (factor_norm d H m h₁ h₂) hz
      (hs hk ⟪Ω,x k⟫_ℂ hx) (hi hk)

theorem compressed_error_ae (hΩ : ‖Ω‖ = 1) (hC : 0 ≤ C)
    (hL : ∀ t, ∀ᵐ k : ℝ, ‖L t k‖ = 1)
    (hU : ∀ a b (x : Kin E), ∀ᵐ k : ℝ, ‖U a b x k‖ = ‖x k‖)
    (hstep : Step U Ω K C d H L) (hm : 0 < m) (hn : n ≤ m)
    (hf : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    ∀ᵐ k : ℝ,
      ‖⟪Ω,compressed U Ω m n (tensor f Ω) k⟫_ℂ - factor d H L m 0 ((n:ℝ)/m) k * f k‖ ≤
        ((n:ℝ)*C/m) * ‖f k‖ := by
  filter_upwards [compressed_error_band hΩ hC hL hU hstep hm hn f,
    amplitude_le hΩ hU m n f, hf] with k h hk hz
  rcases le_or_gt |k| K with hb | hb
  · exact h hb
  rw [hz hb, mul_zero, sub_zero, norm_zero, mul_zero]
  rwa [hz hb, norm_zero] at hk

theorem compressed_error_of_norm (hΩ : ‖Ω‖ = 1) (hC : 0 ≤ C)
    (hL : ∀ t k, ‖L t k‖ = 1)
    (hU : ∀ a b (x : Kin E), ∀ᵐ k : ℝ, ‖U a b x k‖ = ‖x k‖)
    (hstep : Step U Ω K C d H L) (hm : 0 < m) (hn : n ≤ m)
    (hf : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    ∀ᵐ k : ℝ,
      ‖⟪Ω,compressed U Ω m n (tensor f Ω) k⟫_ℂ - factor d H L m 0 ((n:ℝ)/m) k * f k‖ ≤
        ((n:ℝ)*C/m) * ‖f k‖ :=
  compressed_error_ae hΩ hC (fun t => Eventually.of_forall (hL t)) hU hstep hm hn hf

theorem compressed_error (hΩ : ‖Ω‖ = 1) (hC : 0 ≤ C)
    (hL : ∀ t k, ‖L t k‖ = 1) (hloc : Locality U)
    (hstep : Step U Ω K C d H L) (hm : 0 < m) (hn : n ≤ m)
    (hf : ∀ᵐ k : ℝ, K < |k| → f k = 0) :
    ∀ᵐ k : ℝ,
      ‖⟪Ω,compressed U Ω m n (tensor f Ω) k⟫_ℂ - factor d H L m 0 ((n:ℝ)/m) k * f k‖ ≤
        ((n:ℝ)*C/m) * ‖f k‖ :=
  compressed_error_of_norm hΩ hC hL hloc.norm_ae hstep hm hn hf

#print axioms compressed_error_band
#print axioms compressed_error_ae
#print axioms compressed_error_of_norm
#print axioms compressed_error

end ADM.Gowdy.VolumeUVZeno
