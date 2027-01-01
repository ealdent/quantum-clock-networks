import GowdyArealCanonicalHat

/-! # Agreement with the normalized Gowdy Cauchy coordinates

For each positive harmonic, the Cauchy velocity divides the momentum
coefficient by the frequency. We keep this factor explicit.
-/
noncomputable section
namespace ADM.Gowdy.ArealCanonical
open Real
set_option maxHeartbeats 880000
set_option maxRecDepth 2600

variable {ε L r : ℝ}

open Cauchy
variable {d : Data} {φ : Field}

private theorem coefficients (hd : Trace d (r/L) φ) (ε : ℝ) (θ : ℕ → ℝ) (i : ℕ) :
    fourier θ (fun x => position L φ (r,x)) i = √r * fourier θ d.g i ∧
    fourier θ (fun x => momentum ε L φ (r,x)) i =
      ε*L/√r * (fourier θ d.p i + fourier θ d.g i/2) := by
  have ht : Continuous (test θ i) := by unfold test Back.harmonic; fun_prop
  unfold Cauchy.fourier
  constructor
  · rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [position,Q,(hd x).1]
    ring
  rw [←intervalIntegral.integral_div,
    ←intervalIntegral.integral_add ((ht.mul d.p1.continuous).intervalIntegrable _ _)
      (((ht.mul d.g2.continuous).div_const 2).intervalIntegrable _ _),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [momentum,P,(hd x).1,(hd x).2]
  ring

/-- Arbitrary length and time orientation. These are coefficients of the
actual restricted fields at area r, with trace at coordinate time r/L. -/
theorem scaled_coefficients (hL : 0 < L) (hr : 0 < r) (hd : Trace d (r/L) φ)
    (ε : ℝ) (θ : ℕ → ℝ) (i : ℕ) :
    fourier θ (fun x => position L φ (r,x)) i = √L * scaledQ d (r/L) θ i ∧
    fourier θ (fun x => momentum ε L φ (r,x)) i =
      ε * √L * UV.freq i * scaledV d (r/L) θ i := by
  obtain ⟨hq,hp⟩ := coefficients hd ε θ i
  have hs := Real.sqrt_pos.mpr hL
  have ht := Real.sqrt_pos.mpr hr
  have hi := UV.freq_pos i
  rw [hq,hp,scaledQ,scaledV,Real.sqrt_div hr.le]
  constructor
  · field_simp
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring

theorem unit_coefficients (hr : 0 < r) (hd : Trace d r φ) (θ : ℕ → ℝ) (i : ℕ) :
    fourier θ (fun x => position 1 φ (r,x)) i = scaledQ d r θ i ∧
    fourier θ (fun x => momentum 1 1 φ (r,x)) i / UV.freq i = scaledV d r θ i := by
  have ht : Trace d (r/1) φ := by rw [div_one]; exact hd
  have h := scaled_coefficients zero_lt_one hr ht 1 θ i
  simp only [div_one,Real.sqrt_one,one_mul] at h
  exact ⟨h.1,by rw [h.2,mul_div_cancel_left₀ _ (UV.freq_pos i).ne']⟩

theorem snapshot_coefficients (hr : 0 < r) (hf : Smooth2 φ) (θ : ℕ → ℝ) (i : ℕ) :
    fourier θ (fun x => position 1 φ (r,x)) i = scaledQ (snapshot hf hr) r θ i ∧
    fourier θ (fun x => momentum 1 1 φ (r,x)) i / UV.freq i =
      scaledV (snapshot hf hr) r θ i :=
  unit_coefficients hr (snapshot_trace hf hr) θ i

#print axioms scaled_coefficients
#print axioms unit_coefficients
#print axioms snapshot_coefficients

end ADM.Gowdy.ArealCanonical
