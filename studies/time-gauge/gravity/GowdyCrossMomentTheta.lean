import GowdyCrossMomentBase

/-! # The canonical one-form in the dilation coordinates

The variations on the right are actual derivatives along affine paths
of both original data sets. In particular δb includes b times δm.
The integrated one-form identity also holds for continuous test functions. -/

noncomputable section
namespace ADM.Gowdy.Cross.Moment
open Real Cauchy
open OrbitFourier (mean)
open ArealMean (center center_deriv center_means totalP totalP_eq)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {ε L R T : ℝ} {d j : Data} {φ ψ γ : Field}

open ArealCharge (line)

/-- At fixed log area and fixed scale, in the unnormalized wave variables. -/
def theta (d j : Data) (f g : ℝ → ℝ) :=
  ∫ x in 0..2*π, d.p x * f x + j.p x * g x

def deltaB (d j : Data) (f g : ℝ → ℝ) (x : ℝ) :=
  exp (m d) * (g x + mean f * j.g x)

theorem m_line (d e : Data) (a : ℝ) : m (line d e a) = m d + a * m e := by
  unfold m mean
  simp only [line]
  rw [intervalIntegral.integral_add (d.g2.continuous.intervalIntegrable _ _)
    ((continuous_const.mul e.g2.continuous).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  ring

theorem m_rate (d e : Data) :
    HasDerivAt (fun a => m (line d e a)) (m e) 0 := by
  simp_rw [m_line]
  simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (m e)).const_add (m d))

theorem h_rate (d e : Data) (x : ℝ) :
    HasDerivAt (fun a => (center (line d e a)).g x) ((center e).g x) 0 := by
  have hh : HasDerivAt (fun a => (line d e a).g x) (e.g x) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (e.g x)).const_add (d.g x))
  exact hh.sub (m_rate d e)

theorem b_rate (d j e k : Data) (x : ℝ) :
    HasDerivAt (fun a => (shape (line d e a) (line j k a)).g x) (deltaB d j e.g k.g x) 0 := by
  have hh : HasDerivAt (fun a => (line j k a).g x) (k.g x) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (k.g x)).const_add (j.g x))
  refine ((m_rate d e).exp.mul hh).congr_deriv ?_
  rw [m_line]
  simp only [deltaB,line,m,zero_mul,add_zero]
  ring

private theorem centered_pair (d : Data) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in 0..2*π, d.p x * f x) =
      (∫ x in 0..2*π, (center d).p x * (f x - mean f)) + totalP d * mean f := by
  simpa only [ArealMass.theta,ArealMass.p₀,one_mul] using ArealMass.theta_split 1 1 d hf

private theorem shape_pair (d j : Data) (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in 0..2*π, (shape d j).p x * deltaB d j f g x) =
      (∫ x in 0..2*π, j.p x * g x) + D (shape d j) * mean f := by
  rw [D_shape,D,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add ((j.p1.continuous.mul hg).intervalIntegrable _ _)
      (((j.p1.continuous.mul j.g2.continuous).mul continuous_const).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [shape,rescale,deltaB,rescale_mul]
  ring

theorem theta_split (d j : Data) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    theta d j f g = P d j * mean f +
      (∫ x in 0..2*π, (center d).p x * (f x - mean f)) +
      (∫ x in 0..2*π, (shape d j).p x * deltaB d j f g x) := by
  rw [theta,intervalIntegral.integral_add ((d.p1.continuous.mul hf).intervalIntegrable _ _)
    ((j.p1.continuous.mul hg).intervalIntegrable _ _),centered_pair d hf,shape_pair d j f hg,P]
  ring

theorem theta_line (d j e k : Data) :
    theta d j e.g k.g = P d j * deriv (fun a => m (line d e a)) 0 +
      (∫ x in 0..2*π, (center d).p x * deriv (fun a => (center (line d e a)).g x) 0) +
      (∫ x in 0..2*π, (shape d j).p x *
        deriv (fun a => (shape (line d e a) (line j k a)).g x) 0) := by
  simp_rw [(m_rate d e).deriv,fun x => (h_rate d e x).deriv,fun x => (b_rate d j e k x).deriv]
  exact theta_split d j e.g2.continuous k.g2.continuous

#print axioms theta
#print axioms deltaB
#print axioms m_line
#print axioms m_rate
#print axioms h_rate
#print axioms b_rate
#print axioms theta_split
#print axioms theta_line

end ADM.Gowdy.Cross.Moment
