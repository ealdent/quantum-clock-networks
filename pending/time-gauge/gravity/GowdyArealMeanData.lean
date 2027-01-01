import GowdyArealMeanBase

/-! # Homogeneous and mean-free Cauchy data

The two means have symplectic area factor 2π. Equivalently the
conjugate to the mean position is the total canonical momentum.
Rigid translation charge depends only on the mean-free part. -/

noncomputable section
namespace ADM.Gowdy.ArealMean
open Real Back Cauchy
open OrbitFourier (mean)
set_option maxHeartbeats 760000

variable {s t : ℝ} {d e : Data} {f : Wave}

/-- Remove the constant spatial components of position and momentum. -/
def center (d : Data) : Data where
  g x := d.g x - mean d.g
  p x := d.p x - mean d.p
  g2 := d.g2.sub contDiff_const
  p1 := d.p1.sub contDiff_const

theorem center_circle (hd : d.Circle) : (center d).Circle := by
  exact ⟨fun x => congrArg (· - mean d.g) (hd.1 x),fun x => congrArg (· - mean d.p) (hd.2 x)⟩

private theorem integral_center {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in 0..2*π, g x - mean g) = 0 := by
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mean,
    mul_div_cancel₀ _ two_pi_pos.ne',sub_self]

theorem center_means (d : Data) : mean (center d).g = 0 ∧ mean (center d).p = 0 := by
  rw [mean,mean]
  simp only [center,integral_center d.g2.continuous,integral_center d.p1.continuous,zero_div,and_self]

theorem center_idem (d : Data) : center (center d) = center d := by
  obtain ⟨hg,hp⟩ := center_means d
  apply Data.ext
  · intro x
    change (center d).g x - mean (center d).g = _
    rw [hg,sub_zero]
  intro x
  change (center d).p x - mean (center d).p = _
  rw [hp,sub_zero]

theorem center_deriv (d : Data) (x : ℝ) : deriv (center d).g x = deriv d.g x :=
  ((d.g2.differentiable (by norm_num) x).hasDerivAt.sub_const (mean d.g)).deriv

private theorem product_center {g p : ℝ → ℝ} (hg : Continuous g) (hp : Continuous p) :
    (∫ x in 0..2*π, (g x - mean g) * (p x - mean p)) =
      (∫ x in 0..2*π, g x * p x) - 2*π * (mean g * mean p) := by
  have h : Continuous (fun x => p x - mean p) := hp.sub continuous_const
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((hg.mul h).intervalIntegrable _ _)
      ((continuous_const.mul h).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_center hp,mul_zero,sub_zero]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub ((hg.mul hp).intervalIntegrable _ _)
      ((hg.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,← mul_assoc (2*π)]
  have hmg : 2*π * mean g = ∫ x in 0..2*π, g x := mul_div_cancel₀ _ two_pi_pos.ne'
  rw [hmg]

theorem omega_split (d e : Data) :
    Data.omega d e = 2*π * (mean d.g * mean e.p - mean d.p * mean e.g) +
      Data.omega (center d) (center e) := by
  have h (u w : Data) : Data.omega u w =
      (∫ x in 0..2*π, u.g x * w.p x) - (∫ x in 0..2*π, u.p x * w.g x) :=
    intervalIntegral.integral_sub ((u.g2.continuous.mul w.p1.continuous).intervalIntegrable _ _)
      ((u.p1.continuous.mul w.g2.continuous).intervalIntegrable _ _)
  rw [h d e,h (center d) (center e)]
  simp only [center,product_center d.g2.continuous e.p1.continuous,
    product_center d.p1.continuous e.g2.continuous]
  ring

/-- The momentum conjugate to the mean position in the unnormalized pairing. -/
def totalP (d : Data) := ∫ x in 0..2*π, d.p x

theorem totalP_eq (d : Data) : totalP d = 2*π * mean d.p := by
  rw [mean,mul_div_cancel₀ _ two_pi_pos.ne']
  rfl

theorem omega_canonical (d e : Data) :
    Data.omega d e = (mean d.g * totalP e - totalP d * mean e.g) +
      Data.omega (center d) (center e) := by
  rw [omega_split d e,totalP_eq,totalP_eq]
  ring

theorem momentum_split (hd : d.Circle) : d.momentum = (center d).momentum := by
  have hg := d.g2.continuous_deriv (by norm_num)
  have h0 : (∫ x in 0..2*π, deriv d.g x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := d.g)
      (fun x _ => (d.g2.differentiable (by norm_num) x).hasDerivAt)
      (hg.intervalIntegrable _ _)]
    exact sub_eq_zero.mpr (by simpa only [zero_add] using hd.1 0)
  unfold Data.momentum
  simp_rw [center_deriv]
  simp only [center,sub_mul]
  rw [intervalIntegral.integral_sub ((d.p1.continuous.mul hg).intervalIntegrable _ _)
    ((continuous_const.mul hg).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    h0,mul_zero,sub_zero]

#print axioms center
#print axioms center_circle
#print axioms center_means
#print axioms center_idem
#print axioms center_deriv
#print axioms omega_split
#print axioms totalP
#print axioms totalP_eq
#print axioms omega_canonical
#print axioms momentum_split

end ADM.Gowdy.ArealMean
