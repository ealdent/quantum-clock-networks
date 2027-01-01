import SliceWeylModeCreation

/-! # Signed creation amplitudes and the magnetic sign -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open HJ.Flow
open LatticeTT (freq pol turn)
open WaveSharp (Momentum angle phase)
open TorusSpace (Point)
variable {k : Momentum} {h : ℝ}

private theorem phase_sub (u v : ℝ) :
    phase (u-v) = phase u * ((Real.cos v : ℂ) - Complex.I * Real.sin v) := by
  rw [sub_eq_add_neg,WaveSharp.phase_add,phase_trig (-v)]
  simp [sub_eq_add_neg]

private theorem signed_e {F : Quadratures} {α θ y : ℝ}
    (he : ∀ r, standingCreation h F r = (α : ℂ) * phase θ * Real.sin (y+r)) :
    signedCreation h F = Complex.ofReal (α / Real.sqrt 2) * phase (θ-y) := by
  simp only [signedCreation,he,Real.sin_add_pi_div_two,add_zero,
    Complex.ofReal_div,phase_sub]
  ring

private theorem signed_b {F : Quadratures} {α θ y : ℝ}
    (he : ∀ r, standingCreation h F r = (α : ℂ) * (Complex.I * phase θ) * Real.cos (y+r)) :
    signedCreation h F = Complex.ofReal (α / Real.sqrt 2) * phase (θ-y) := by
  simp only [signedCreation,he,Real.cos_add_pi_div_two,add_zero,Complex.ofReal_neg,
    Complex.ofReal_div,phase_sub]
  let w : ℂ := -(α:ℂ) * phase θ * Real.cos y / Real.sqrt 2
  have hi := Complex.I_mul_I
  linear_combination (norm := (unfold w; ring)) w * hi

theorem scale_signed (hh : 0 ≤ h) {ω a : ℝ} (hω : 0 < ω) (ha : 0 < a) :
    Real.sqrt (h/2) * (ω^2 * Real.sqrt (2/ω) / (2*a)) / Real.sqrt 2 =
      Real.sqrt h / (2*a) * Real.sqrt (ω^3 / 2) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ h/2),
    Real.sq_sqrt (by positivity : 0 ≤ 2/ω),Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)),
    Real.sq_sqrt hh,Real.sq_sqrt (by positivity : 0 ≤ ω^3/2)]
  field_simp

/-- The unsmeared signed polarization factor before spatial averaging. -/
def signedFactor (k : Momentum) (d : Fin 2) : Slot → ℝ
  | .E i j => pol k d i j
  | .B i j => turn k (pol k d) i j / freq k

theorem signed_read (c : ℝ) (hh : 0 ≤ h) (hk : k ≠ 0) (d : Fin 2) (u : Slot)
    (t : ℝ) (x : Point) :
    signedCreation h (read c hk d u t x) =
      Complex.ofReal (Real.sqrt h / (2 * size c t) * Real.sqrt (freq k ^ 3 / 2) *
        signedFactor k d u) * phase (freq k * DeSitter.eta c t - angle k x) := by
  have hw := LatticeTT.freq_pos hk
  have hs := scale_signed hh hw (size_pos c t)
  rw [← hs]
  cases u with
  | E i j =>
    rw [signed_e (creation_E c h hk d i j t x),signedFactor]
    congr 2
    ring
  | B i j =>
    rw [signed_b (creation_B c h hk d i j t x),signedFactor]
    congr 2
    field_simp

#print axioms scale_signed
#print axioms signed_read
end ADM.Slice.Tidal.Mode
