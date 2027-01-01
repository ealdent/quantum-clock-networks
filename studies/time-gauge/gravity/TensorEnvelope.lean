import TensorRegular

/-! # The positive-frequency tensor evolution is a transport solution

Both signs of the background phase and every normalizable complex
Riccati datum are allowed. The time map is the exact homogeneous
characteristic written in terms of the integrated volume.
-/
noncomputable section
namespace ADM.Cone.Volume.WKB
open Quantum.HJ Quantum.HJ.Flow KG Set
open scoped Real Topology
set_option maxHeartbeats 990000

variable {c k V : ℝ} {d : ℂ}

theorem time_deriv (c : ℝ) (hV : 0 < V) :
    HasDerivAt (time c) (V⁻¹ / (3*hubble c)) V :=
  (Real.hasDerivAt_log hV.ne').div_const _

theorem time_cube (hc : c ≠ 0) (hV : 0 < V) : size c (time c V)^3 = V := by
  have hh : hubble c ≠ 0 := by unfold hubble; exact div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
  rw [size,← Real.exp_nat_mul,time]
  norm_num
  rw [show 3 * (hubble c * (Real.log V / (3 * hubble c))) = Real.log V by field_simp,
    Real.exp_log hV]

theorem time_area (hc : c ≠ 0) (hV : 0 < V) :
    inverseArea V = (size c (time c V)^2)⁻¹ := by
  have h := area_scale (hubble c * time c V)
  change inverseArea (size c (time c V)^3) = _ at h
  rw [time_cube hc hV] at h
  exact h

theorem tensor_dtime (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (hV : 0 < V) (x : ℝ) :
    dt (tensor c k d) (V,x) =
      ((V⁻¹ / (3*hubble c) : ℝ):ℂ) * deriv (fun t => tensorWave c k d t x) (time c V) := by
  have he : Differentiable ℝ (fun t => tensorWave c k d t x) :=
    fun t => (Gaussian.dt (size c) (width c k d) k (size_c2 c).continuous (size_pos c)
      (width_deriv c k d hc (right_ne_zero_of_mul hd.ne')) t x
      (width_pos c k d hc hk hd t)).differentiableAt
  rw [← Complex.real_smul]
  exact ((he (time c V)).hasDerivAt.scomp V (time_deriv c hV)).deriv

private theorem transport {a : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (x : ℝ) (P X Y : ℂ)
    (he : Complex.I * P = -((a:ℂ)^3)⁻¹ * X + (a:ℂ) * (k:ℂ)^2 * (x:ℂ)^2 * Y / 4) :
    2 * Complex.I * (c:ℂ) * ((((a^3)⁻¹ / (3*hubble c) : ℝ):ℂ) * P) -
      ((8 / (3*(a^3)^2) : ℝ):ℂ)*X + ((2*k^2/3*(a^2)⁻¹*x^2 : ℝ):ℂ)*Y = 0 := by
  have h₁ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h₂ : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  unfold hubble
  push_cast
  rw [show 2 * Complex.I * (c:ℂ) * (((((a:ℂ)^3)⁻¹) / (3*(-(c:ℂ)/4))) * P) =
    -8/(3*(a:ℂ)^3) * (Complex.I * P) by field_simp; ring, he]
  field_simp
  ring

theorem tensor_transport (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im)
    (hV : 0 < V) (x : ℝ) :
    2 * Complex.I * (c:ℂ) * dt (tensor c k d) (V,x) -
      ((8 / (3*V^2) : ℝ) : ℂ) * dx (dx (tensor c k d)) (V,x) +
      ((2*k^2/3 * inverseArea V * x^2 : ℝ) : ℂ) * tensor c k d (V,x) = 0 := by
  rw [tensor_dtime hc hk hd hV,time_area hc hV]
  have h := transport (size_pos c (time c V)) hc x _ _ _ (evolves c k d hc hk hd (time c V) x)
  rw [time_cube hc hV] at h
  exact h

theorem tensor_envelope (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (T : ℝ) :
    Envelope c k T (tensor c k d) :=
  ⟨tensor_c2 hc hk hd, fun _ hV => tensor_transport hc hk hd (lt_of_lt_of_le zero_lt_one hV.1)⟩

theorem tensor_normalized (hc : c ≠ 0) (hk : 0 < k) (hd : 0 < c*d.im) (V : ℝ) :
    (∫ x : ℝ, ‖tensor c k d (V,x)‖^2) = 1 :=
  Gaussian.normalized (size c) (width c k d) (time c V) (width_pos c k d hc hk hd _)

#print axioms time_deriv
#print axioms time_cube
#print axioms time_area
#print axioms tensor_dtime
#print axioms tensor_transport
#print axioms tensor_envelope
#print axioms tensor_normalized
end ADM.Cone.Volume.WKB
