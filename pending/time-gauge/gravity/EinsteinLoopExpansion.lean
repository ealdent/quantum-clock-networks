import EinsteinLoopFifth

/-! # Odd-order phase for the actual three de Sitter legs -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {u f : ℝ → ℂ}

def e₁ (T : Triple) := T.x⁻¹ + T.y⁻¹ + T.z⁻¹
def e₂ (T : Triple) := T.x⁻¹ * T.y⁻¹ + T.y⁻¹ * T.z⁻¹ + T.z⁻¹ * T.x⁻¹
def e₃ (T : Triple) := T.x⁻¹ * T.y⁻¹ * T.z⁻¹

def ptime (c : ℝ) (u : ℝ → ℂ) (r : ℝ) := path c r * u r

theorem slow_mix (c : ℝ) (f : ℝ → ℂ) (g : Triad) :
    let u := raise c f
    let v := ptime c u
    let w := ptime c v
    let T := frequencies g
    slow c f g = mix 1 1 (mix 1 (e₂ T) (ptime c w) v) (mix (e₁ T) (e₃ T) w u) := by
  funext r
  simp only [slow,leg,ptime,mix,e₁,e₂,e₃,frequencies]
  push_cast
  ring

theorem odd_eval (j : ℕ) (hu : Bump s t u) (hr : Par 1 u) (hc : c ≠ 0)
    (A B C : ℝ) :
    let v := ptime c u
    let w := ptime c v
    let a := mix 1 B (ptime c w) v
    let b := mix A C w u
    oddPair j s t c (mix 1 1 a b) (mix 1 1 a b) =
      A * ((↑(j+j+1:ℕ):ℝ) * mass s t c (jet c w j)) +
      A*B * ((↑(j+j+1:ℕ):ℝ) * mass s t c (jet c v j)) +
      B*C * ((↑(j+j+1:ℕ):ℝ) * mass s t c (jet c u j)) +
      C * cross j s t c (ptime c w) u := by
  intro v w a b
  have hv : Bump s t v := path_mul hu hc
  have hw : Bump s t w := path_mul hv hc
  have hx : Bump s t (ptime c w) := path_mul hw hc
  have ha : Bump s t a := mix_bump hx hv _ _
  have hb : Bump s t b := mix_bump hw hu _ _
  have rv : Par (-1) v := hr.mul_path c
  have rw' : Par 1 w := by simpa only [neg_neg] using rv.mul_path c
  have ra : Par (-1) a := (rw'.mul_path c).mix rv _ _
  have rb : Par 1 b := rw'.mix hr _ _
  have he : oddPair j s t c (mix 1 1 a b) (mix 1 1 a b) = cross j s t c a b := by
    rw [odd_mix_left j ha hb (mix_bump ha hb 1 1),odd_mix_right j ha hb ha,
      odd_mix_right j ha hb hb,odd_zero j ha c ra,odd_zero j hb c rb]
    unfold cross
    ring
  rw [he]
  change cross j s t c (mix 1 B (ptime c w) v) (mix A C w u) = _
  rw [cross_mix j hx hv hb,cross_comm j s t c (ptime c w),cross_comm j s t c v,
    cross_mix j hw hu hx,cross_mix j hw hu hv,cross_comm j s t c w (ptime c w),
    cross_comm j s t c u (ptime c w),cross_comm j s t c u v]
  have hw' : cross j s t c (ptime c w) w = (↑(j+j+1:ℕ):ℝ) * mass s t c (jet c w j) := cross_path j hw hc
  have hv' : cross j s t c w v = (↑(j+j+1:ℕ):ℝ) * mass s t c (jet c v j) := cross_path j hv hc
  have hu' : cross j s t c v u = (↑(j+j+1:ℕ):ℝ) * mass s t c (jet c u j) := cross_path j hu hc
  rw [hw',hv',hu']
  ring

theorem odd_slow (j : ℕ) (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0) (g : Triad) :
    let u := raise c f
    let v := ptime c u
    let w := ptime c v
    let T := frequencies g
    oddPair j s t c (slow c f g) (slow c f g) =
      e₁ T * ((↑(j+j+1:ℕ):ℝ) * mass s t c (jet c w j)) +
      e₁ T * e₂ T * ((↑(j+j+1:ℕ):ℝ) * mass s t c (jet c v j)) +
      e₂ T * e₃ T * ((↑(j+j+1:ℕ):ℝ) * mass s t c (jet c u j)) +
      e₃ T * cross j s t c (ptime c w) u := by
  have hr' : Par 1 (raise c f) := fun r => by
    simp only [raise,map_mul,hr,Complex.conj_ofReal,one_mul]
  rw [slow_mix c f g]
  exact odd_eval j (h.raise c) hr' hc _ _ _

theorem fifth_slow (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0) (g : Triad) :
    let u := raise c f
    let v := ptime c u
    let w := ptime c v
    let T := frequencies g
    fifth s t c (slow c f g) (slow c f g) =
      e₁ T * (5 * mass s t c (jet c w 2)) +
      e₁ T * e₂ T * (5 * mass s t c (jet c v 2)) +
      e₂ T * e₃ T * (5 * mass s t c (jet c u 2)) +
      e₃ T * cross 2 s t c (ptime c w) u := by
  simpa only [oddPair_two,show (2+2+1:ℕ)=5 from rfl,Nat.cast_ofNat] using odd_slow 2 h hr hc g

#print axioms slow_mix
#print axioms fifth_slow
#print axioms odd_slow
end ADM.Quantum.HJ.TensorCubic.Loop
