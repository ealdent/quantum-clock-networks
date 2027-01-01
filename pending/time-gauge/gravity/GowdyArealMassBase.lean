import GowdyArealMean

/-! # Canonical normalization for a fixed areal scale

The conjugate of the mean field is the spatial integral of the
signed momentum density. The scale multiplying the spatial period
appears both in that momentum and in the homogeneous evolution. -/

noncomputable section
namespace ADM.Gowdy.ArealMass
open Real Back Cauchy ArealMean
open OrbitFourier (mean)
set_option maxHeartbeats 760000

variable {ε L R s T : ℝ} {d e : Data} {f : Wave}

/-- Circumference factor in the homogeneous canonical pair. -/
def M (L : ℝ) := 2 * π * L

theorem M_pos (hL : 0 < L) : 0 < M L := mul_pos two_pi_pos hL

/-- Total signed canonical momentum. -/
def p₀ (ε L : ℝ) (d : Data) := ε * L * totalP d

/-- Raw scalar canonical one-form at a fixed time and scale. -/
def theta (ε L : ℝ) (d : Data) (h : ℝ → ℝ) :=
  ∫ x in 0..2*π, ε * L * d.p x * h x

theorem p₀_eq (ε L : ℝ) (d : Data) : p₀ ε L d = ε * M L * mean d.p := by
  rw [p₀,totalP_eq,M]
  ring

theorem p₀_integral (ε L : ℝ) (d : Data) :
    p₀ ε L d = ∫ x in 0..2*π, ε * L * d.p x := by
  rw [intervalIntegral.integral_const_mul]
  rfl

theorem p₀_center (ε L : ℝ) (d : Data) : p₀ ε L (center d) = 0 := by
  rw [p₀_eq,(center_means d).2,mul_zero]

theorem theta_split (ε L : ℝ) (d : Data) {h : ℝ → ℝ} (hh : Continuous h) :
    theta ε L d h = theta ε L (center d) (fun x => h x - mean h) + p₀ ε L d * mean h := by
  have hz : (∫ x in 0..2*π, h x - mean h) = 0 := by
    rw [intervalIntegral.integral_sub (hh.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,mean,
      mul_div_cancel₀ _ two_pi_pos.ne',sub_self]
  have hc : Continuous (fun x => h x - mean h) := hh.sub continuous_const
  have hp : Continuous (fun x => ε * L * d.p x) := continuous_const.mul d.p1.continuous
  have he : theta ε L (center d) (fun x => h x - mean h) =
      theta ε L d (fun x => h x - mean h) := by
    simp only [theta,center,mul_sub (ε * L),sub_mul]
    rw [intervalIntegral.integral_sub ((hp.mul hc).intervalIntegrable _ _)
        ((continuous_const.mul hc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,hz,mul_zero,sub_zero]
  rw [he,p₀_integral]
  unfold theta
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub ((hp.mul hh).intervalIntegrable _ _)
    ((hp.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,sub_add_cancel]

theorem theta_data (ε L : ℝ) (d e : Data) :
    theta ε L d e.g = theta ε L (center d) (center e).g + p₀ ε L d * mean e.g :=
  theta_split ε L d e.g2.continuous

theorem omega_split (ε L : ℝ) (d e : Data) :
    ε * L * Data.omega d e = ε * L * Data.omega (center d) (center e) +
      (mean d.g * p₀ ε L e - p₀ ε L d * mean e.g) := by
  rw [omega_canonical d e,p₀,p₀]
  ring

theorem square_split (d : Data) :
    (∫ x in 0..2*π, (d.p x)^2) =
      (∫ x in 0..2*π, ((center d).p x)^2) + totalP d * mean d.p := by
  simpa only [theta,p₀,center,one_mul,sq] using theta_split 1 1 d d.p1.continuous

#print axioms M
#print axioms M_pos
#print axioms p₀
#print axioms theta
#print axioms p₀_eq
#print axioms p₀_integral
#print axioms p₀_center
#print axioms theta_split
#print axioms theta_data
#print axioms omega_split
#print axioms square_split

end ADM.Gowdy.ArealMass
