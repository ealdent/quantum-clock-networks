import TorusCanonicalTidalPlane

/-! The common initial phase and the uniqueness of the standing-mode calibration. -/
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

def launchPhase (s c : ℝ) (i : Site) : ℝ :=
  siteFreq i * DeSitter.eta c (proper s c 0)

theorem launchPhase_eq (s : ℝ) (hc : c ≠ 0) (i : Site) :
    launchPhase s c i = -gain s c i := by
  have he := inverse_gain s hc i
  have hk := siteFreq_pos i
  have hh := rate_ne hc
  rw [launchPhase,eta_eq _ _ hc,add_zero]
  calc
    _ = -(1 / (hubble c * exp s / siteFreq i)) := by field_simp
    _ = _ := by rw [← he,one_div,one_div,inv_inv]

theorem angle_from_launch (s t : ℝ) (hc : c ≠ 0) (i : Site) :
    siteFreq i * DeSitter.eta c (proper s c t) =
      wave s c t i + launchPhase s c i := by
  rw [angle_eq _ _ hc,launchPhase]
  ring

/-- Variables in the actual chart, prior to the nonlinear clip. -/
def measured (β : ScaleTT.Frame) (s c t : ℝ) (i : Site) (z : ℂ) : ℂ :=
  let f := Mode.unitSolution c (siteFreq i) (siteFreq_pos i) z.re z.im
  let τ := proper s c t
  Complex.mk (β.width i * f.x τ) (f.p τ / β.width i)

theorem calibrated (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (i : Site) (z : ℂ) :
    measured β s c t i z = row s c t i
      (rotor (wave s c t i) * (rotor (launchPhase s c i) * z)) := by
  dsimp only [measured]
  rw [unit_row hb hc,angle_from_launch _ _ hc,rotor_add,mul_assoc]

theorem calibrated_one (hb : Matched 0 β) (hc : c ≠ 0) (t : ℝ) (i : Site) (Q P : ℝ) :
    let ω := siteFreq i
    let f := Mode.unitSolution c ω (siteFreq_pos i) Q P
    Complex.mk (Real.sqrt (ω/2) * f.x (t/hubble c)) (f.p (t/hubble c) / Real.sqrt (ω/2)) =
      row 0 c t i (rotor (wave 0 c t i) * (rotor (-(ω/hubble c)) * Complex.mk Q P)) := by
  have hp : launchPhase 0 c i = -(siteFreq i/hubble c) := by
    rw [launchPhase,eta_eq _ _ hc,zero_add,Real.exp_zero,mul_one]
    ring
  have h := calibrated hb hc t i (Complex.mk Q P)
  simpa only [measured,hb i,Pair.width,Real.exp_zero,one_mul,hp,proper,zero_add] using h

/-- Once the oscillator, clock and widths have been fixed, matching every
initial pair determines the instantaneous map among all functions. -/
theorem unique (hb : Matched s β) (hc : c ≠ 0) (t : ℝ) (i : Site)
    (T : ℂ → ℂ) (ht : ∀ z : ℂ,
      T (rotor (wave s c t i) * (rotor (launchPhase s c i) * z)) = measured β s c t i z) :
    T = row s c t i := by
  funext z
  let θ := wave s c t i + launchPhase s c i
  have hv := ht (rotor (-θ) * z)
  rw [calibrated hb hc,← mul_assoc,← rotor_add,← mul_assoc,← rotor_add,
    show wave s c t i + launchPhase s c i + -θ = 0 from add_neg_cancel θ,
    rotor_zero,one_mul] at hv
  exact hv

#print axioms calibrated
#print axioms calibrated_one
#print axioms unique
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
