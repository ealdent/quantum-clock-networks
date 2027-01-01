import GowdyArealMixForm

/-! # Mixed log-scale backreaction along actual vacuum solutions

The derivative with respect to log scale holds the centered normalized
data and the original integrated momentum fixed. The differentiated
endpoint cancels the extra term in the original scale force.
-/
noncomputable section
namespace ADM.Gowdy.ArealMix
open Filter MeasureTheory Real Cauchy ArealMean ArealMass ArealReduction
open OrbitFourier (mean)
open ArealCanonical (Q P)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {ε L R s c : ℝ} {d : Data} {φ γ : Field}

theorem pressure_center (ε L R : ℝ) (d : Data) :
    (∫ x in 0..2*π, pressure ε L R d x) =
      (∫ x in 0..2*π, pressure ε L R (center d) x) +
        2*π * (ε/(2*L)*(mean d.p)^2 - ε*L/(8*R^2)*(mean d.g)^2) := by
  have he (w : Data) : (∫ x in 0..2*π, pressure ε L R w x) =
      ε/(2*L)*(∫ x in 0..2*π, kinetic w x) -
      ε*L/(8*R^2)*(∫ x in 0..2*π, square w x) := by
    unfold pressure
    rw [intervalIntegral.integral_sub
      ((continuous_const.mul (kinetic_cont w)).intervalIntegrable _ _)
      ((continuous_const.mul (square_cont w)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [he, he, kinetic_split d, square_split d]
  ring

private theorem mean_pressure (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (m v : ℝ) :
    2*π * (ε/(2*L)*(P ε L R m v)^2 - ε*L/(8*R^2)*(Q R m)^2) =
      ε*(ε * M L * v)^2/(2 * M L * R) + ε * M L * m * v / (2*R) := by
  simp only [M, P, Q, mul_pow, div_pow, hε, sq_sqrt hR.le]
  field_simp
  ring

theorem pressure_split (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (d : Data) :
    (∫ x in 0..2*π, pressure ε L R (normalize ε L R d) x) =
      (∫ x in 0..2*π, pressure ε L R (center (normalize ε L R d)) x) +
        (ε * (p₀ ε L d)^2/(2 * M L * R) + ε * M L * mean d.g * mean d.p / (2*R)) := by
  rw [pressure_center, (mean_normalize ε L R d).1, (mean_normalize ε L R d).2,
    mean_pressure hε hL hR, p₀_eq]

theorem hamiltonian_rate (hL : 0 < L) (hR : 0 < R) (ε : ℝ) (z : Data) (p : ℝ) :
    HasDerivAt (hamiltonian ε R z p)
      ((-(∫ x in 0..2*π, pressure ε L R z x)) - ε * p^2 / (2 * M L * R)) (log L) := by
  have ha := ((((hasDerivAt_exp (log L)).const_mul (2*π)).const_mul 2).mul_const R)
  have hb := (hasDerivAt_const (log L) (ε * p^2)).div ha (by positivity)
  refine ((force_deriv hL hR ε z).add hb).congr_deriv ?_
  simp only [M, exp_log hL]
  field_simp
  ring

def positionAt (L : ℝ) (φ : Field) (R : ℝ) := mean (fun x => φ (R/L,x))

def piMixed (ε L : ℝ) (φ γ : Field) (R : ℝ) :=
  shifted ε L (positionAt L φ R) (piAt ε L φ γ R)

theorem position_trace (h : Trace d (R/L) φ) : positionAt L φ R = mean d.g :=
  congrArg mean (funext fun x => (h x).1)

theorem position_rate (h : Development d (R/L) c φ γ) (hL : 0 < L) (hR : 0 < R) :
    HasDerivAt (positionAt L φ) (mean d.p / R) R := by
  let f : Back.Wave := ⟨φ, h.field, h.wave, h.periodic⟩
  have hi := coordinates_trace (f := f) h.trace
  have ha := (((hasDerivAt_log hR.ne').sub_const (log R)).const_mul (mean d.p)).const_add
    (mean d.g)
  rw [← div_eq_mul_inv] at ha
  refine ha.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hR] with S hS
  change m f (S/L) = mean d.g + mean d.p * (log S - log R)
  rw [m_eq f (div_pos hR hL) (div_pos hS hL), hi.1, hi.2,
    div_div_div_cancel_right₀ hL.ne', log_div hS.ne' hR.ne']

theorem endpoint_rate (h : Development d (R/L) c φ γ) (hL : 0 < L) (hR : 0 < R) (ε : ℝ) :
    HasDerivAt (fun a => counter ε L (positionAt L φ a))
      (ε * M L * mean d.g * mean d.p / (2*R)) R := by
  refine (counter_rate ε (hasDerivAt_const R L) (position_rate h hL hR) hL).congr_deriv ?_
  simp only [dCounter, deriv_const, mul_zero, zero_add, position_trace h.trace]
  ring

/-- Hamilton's equation for the corrected log-scale momentum, with the
mean and all nonzero oscillators retained. -/
theorem backreaction (h : Development d (R/L) c φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    HasDerivAt (piMixed ε L φ γ)
      (-deriv (hamiltonian ε R (center (normalize ε L R d)) (p₀ ε L d)) (log L)) R := by
  refine ((ArealReduction.backreaction h hε hL hR).sub
    (endpoint_rate h hL hR ε)).congr_deriv ?_
  rw [(force_deriv hL hR ε _).deriv, (hamiltonian_rate hL hR ε _ _).deriv,
    pressure_split hε hL hR]
  ring

#print axioms pressure_center
#print axioms pressure_split
#print axioms hamiltonian_rate
#print axioms positionAt
#print axioms piMixed
#print axioms position_trace
#print axioms position_rate
#print axioms endpoint_rate
#print axioms backreaction

end ADM.Gowdy.ArealMix
