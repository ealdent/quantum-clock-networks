import TorusCanonicalTidalTime

/-! The installed calibration on the real canonical plane. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}

/-- The real-linear map on a single standing mode, using the coefficients
of the scheme defining `install`. -/
def row (s c t : ℝ) (i : Site) (z : ℂ) : ℂ :=
  (geometry s c t).p i * z + (geometry s c t).q i * conj z

theorem row_eq (s c t : ℝ) (i : Site) (z : ℂ) :
    row s c t i z = Complex.mk (exp (-t) * z.re - (1/gain s c i)*z.im) (exp t*z.im) := by
  change sendA (1/gain s c i) t * z + sendB (1/gain s c i) t * conj z = _
  apply Complex.ext <;> simp [sendA,sendB,-Complex.ofReal_exp] <;> ring

/-- No free choice of shear sign or of the scale multiplying momentum. -/
theorem row_scale (s t : ℝ) (hc : c ≠ 0) (i : Site) (C D : ℝ) :
    let ω := siteFreq i
    let a := size c (proper s c t)
    let b := width s i
    Complex.mk (b*((C - hubble c * a / ω * D)/a)) (ω/2*(a*D)/b) =
      row s c t i (Complex.mk (Real.sqrt (ω/2)*C) (Real.sqrt (ω/2)*D)) := by
  dsimp only
  rw [size_eq _ _ hc,row_eq,inverse_gain _ hc,Real.exp_add,Real.exp_neg,Pair.width]
  apply Complex.ext
  · simp only
    field_simp
  · simp only
    have hω := siteFreq_pos i
    have h := Real.sq_sqrt (show 0 ≤ siteFreq i / 2 by positivity)
    field_simp
    rw [h]
    ring

/-- The measured oscillator coordinates, with the matched widths of the
actual chart and the existing Hamiltonian solution. -/
theorem solution_row (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (i : Site) (A B : ℝ) :
    let ω := siteFreq i
    let τ := proper s c t
    let f := DeSitter.solution c ω (siteFreq_pos i) A B
    Complex.mk (β.width i * f.x τ) (f.p τ / β.width i) =
      row s c t i (Complex.mk (Real.sqrt (ω / 2) * DeSitter.cosine c ω A B τ)
        (Real.sqrt (ω / 2) * DeSitter.sine c ω A B τ)) := by
  dsimp only
  rw [hb i]
  exact row_scale s t hc i _ _

theorem sqrt_cancel (hω : 0 < ω) : Real.sqrt (ω/2) * Real.sqrt (2/ω) = 1 := by
  rw [← Real.sqrt_mul (by positivity),show ω/2*(2/ω) = 1 by field_simp, Real.sqrt_one]

theorem rotate_pair (θ Q P : ℝ) :
    rotor θ * Complex.mk Q P =
      Complex.mk (Real.cos θ * Q + Real.sin θ * P)
        (-Real.sin θ * Q + Real.cos θ * P) := by
  rw [rotor_form]
  apply Complex.ext <;> simp [-Complex.ofReal_sin,-Complex.ofReal_cos]
  ring

/-- The normalized free oscillator used by the curvature readout. -/
theorem unit_row (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (i : Site) (Q P : ℝ) :
    let ω := siteFreq i
    let τ := proper s c t
    let f := Mode.unitSolution c ω (siteFreq_pos i) Q P
    Complex.mk (β.width i * f.x τ) (f.p τ / β.width i) =
      row s c t i (rotor (ω * DeSitter.eta c τ) * Complex.mk Q P) := by
  dsimp only [Mode.unitSolution]
  rw [solution_row hb hc,rotate_pair]
  congr 1
  have h := sqrt_cancel (siteFreq_pos i)
  simp only [DeSitter.cosine,DeSitter.sine,DeSitter.rot,Gowdy.UV.Step.top,Gowdy.UV.Step.bot]
  apply Complex.ext
  · simp only
    linear_combination (Real.cos (siteFreq i * DeSitter.eta c (proper s c t))*Q +
      Real.sin (siteFreq i * DeSitter.eta c (proper s c t))*P) * h
  · simp only
    linear_combination (-Real.sin (siteFreq i * DeSitter.eta c (proper s c t))*Q +
      Real.cos (siteFreq i * DeSitter.eta c (proper s c t))*P) * h

#print axioms row_eq
#print axioms solution_row
#print axioms unit_row
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
