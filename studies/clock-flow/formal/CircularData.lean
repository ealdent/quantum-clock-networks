import ClockFlow.CayleyMeasure
import ClockFlow.SpectralSurvey

/-! A circular measurement with a finite comparison function.
All error propagation after the displayed moment conditions is
independent of spectral multiplicities. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

open Real

def chordArc (F : ℝ → ℝ) (t : ℝ) := 2-2*cos (F t-t)

structure CircleData (T : ℝ → ℝ) (b ε : ℝ) where
  F : ℝ → ℝ
  D : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  offset : 1 ≤ |b|
  bound : |b| ≤ 3
  source : Continuous T
  cont : Continuous F
  orientation : Monotone F
  angles : ∀ t, F t-t ∈ Set.Icc (-(π/2)) (π/2)
  link : ∀ y, F (angle (y+b)) = angle (T y)
  pin₀ : F 0 = 0
  pin₁ : F π = π
  pin₂ : F (angle b) = angle b
  nonneg : 0 ≤ D
  coarse : D ≤ 1/1000000
  max : ∃ t, chordArc F t = D^2
  all : ∀ t, chordArc F t ≤ D^2
  size : Bound A B C D
  trial : Trial (fun t => cos (F t-t)-1) (fun t => sin (F t-t)) (angular F A B C) D ε

namespace CircleData
variable {T : ℝ → ℝ} (h : CircleData T b ε)

theorem line_bound (y : ℝ) : chord2 (T y) (y+b) ≤ h.D^2 := by
  have d := h.all (angle (y+b))
  rw [chordArc,h.link,cos_sub] at d
  rw [← chart_norm,← angle_cos,← angle_cos,← angle_sin,← angle_sin]
  linarith [sin_sq_add_cos_sq (angle (T y)),sin_sq_add_cos_sq (angle (y+b))]

theorem arcMax : ∃ t, h.D ≤ 2*|sin (h.F t-t)| := by
  obtain ⟨t,z⟩ := h.max
  have v : 0 ≤ cos (h.F t-t) :=
    cos_nonneg_of_mem_Icc (h.angles t)
  refine ⟨t,?_⟩
  apply le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by decide) (by positivity)
  rw [mul_pow,sq_abs,← z,chordArc]
  nlinarith [cos_le_one (h.F t-t),sin_sq_add_cos_sq (h.F t-t)]

def pins (k : 0 ≤ ε) : Pins h.A h.B h.C h.D ε where
  R := angular h.F h.A h.B h.C
  initial := h.coarse
  nonneg := h.nonneg
  budget := h.size.angular_crest h.coarse h.cont h.orientation h.angles (h.trial.unit k)
  left := ⟨π,by simp [angular,low,h.pin₁]; ring⟩
  right := ⟨0,by simp [angular,low,h.pin₀]; ring⟩
  third := by
    refine ⟨angle b,cos (angle b),sin (angle b),abs_cos_le_one _,?_,?_⟩
    · rw [angle_sin,imagPart,abs_div,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_of_pos (by positivity : 0 < 1+b^2),le_div_iff₀ (by positivity)]
      nlinarith [h.offset,h.bound,sq_abs b]
    · simp [angular,h.pin₂]
  worst := by
    obtain ⟨t,p⟩ := h.arcMax
    exact ⟨t,cos t,sin t,abs_cos_le_one _,abs_sin_le_one _,by
      rw [angular,add_sub_cancel]; exact p⟩

theorem onLine (y : ℝ) :
    restOnLine T b h.A h.B h.C y = angular h.F h.A h.B h.C (angle (y+b)) := by
  rw [restOnLine,angular,h.link,sin_sub,angle_cos,angle_cos,angle_sin,angle_sin,← chart_sine]
  ring

theorem measured (k : 0 ≤ ε) :
    energy (fun y => (restOnLine T b h.A h.B h.C y)^2) ≤ 1000000*ε^2 := by
  simp_rw [h.onLine]
  apply (line_integral h.trial.cr h.bound).trans
  have z := h.trial.full k 0
  have a := (h.pins k).square k
  have p : (10*ε+h.D^2)^2 ≤ (20*ε)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith [mul_le_mul_of_nonneg_right pi_lt_four.le (sq_nonneg (10*ε+h.D^2)),sq_nonneg ε]

def survey (k : 0 ≤ ε) : Survey T b ε :=
  ⟨h.A,h.B,h.C,h.D,h.bound,h.source,h.size,h.pins k,h.line_bound,h.measured k⟩

end CircleData
end ClockFlow.Calibration
