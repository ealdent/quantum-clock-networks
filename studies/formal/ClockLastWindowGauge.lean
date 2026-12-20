import Formal.ClockLastWindowDelay
import Formal.ClockToneReadDisk

/-!
A common phase on the step changes lag k by its kth power. Neither rays nor triangle phases depend on it. When the first allowed lag vanishes, put the next lag on the positive axis instead.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

def adjust (w : ℂ) (f : ℕ → X → ℂ) (i : ℕ) := w^i • f i

theorem cancel (p : Complex.normSq w = 1) (i : ℕ) : conj (w^i) * w^i = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,map_pow,p,one_pow,Complex.ofReal_one]

theorem adjusted (u : Orbit f) (p : Complex.normSq w = 1) : Orbit (adjust w f) := by
  constructor
  · intro i
    rw [adjust,dot_scale_l,dot_scale_r,u.normal,mul_one,cancel p]
  intro k i j
  simp only [adjust,dot_scale_l,dot_scale_r,u.shift,pow_add,map_mul]
  linear_combination conj (w^i) * w^j * dot (f i) (f j) * (cancel p k)

theorem shifted (w : ℂ) (f : ℕ → X → ℂ) (i : ℕ) :
    lag (adjust w f) i = w^i * lag f i := by
  rw [SignWindow.lag,adjust,adjust,pow_zero,one_smul,dot_scale_r]
  rfl

theorem unchanged (p : Complex.normSq w = 1) (f : ℕ → X → ℂ) (i j : ℕ) :
    triangle (adjust w f) i j = triangle f i j := by
  rw [triangle,triangle,shifted,shifted,shifted,map_mul]
  have e := cancel p (i+j)
  rw [pow_add] at e
  rw [pow_add]
  linear_combination lag f i * lag f j * conj (lag f (i+j)) * e

theorem turn_real (z : ℂ) (p : 0 < t) :
    ∃ w : ℂ, Complex.normSq w = 1 ∧ w^t * z = (‖z‖ : ℂ) := by
  have h : (t:ℝ) ≠ 0 := by positivity
  refine ⟨ToneRead.spin (-z.arg / t),?_,?_⟩
  · rw [Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]
  rw [ToneRead.power,mul_div_cancel₀ _ h,← ToneRead.conj_spin]
  calc
    _ = conj (ToneRead.spin z.arg) * ((‖z‖ : ℂ) * ToneRead.spin z.arg) := by
      rw [ToneRead.polar]
    _ = _ := by
      rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
        ToneRead.unit,one_pow,Complex.ofReal_one,mul_one]

theorem choose_phase (g : Gap f t) (p : 0 < t) :
    ∃ w : ℂ, Complex.normSq w = 1 ∧ Gap (adjust w f) t ∧
      lag (adjust w f) t = (‖lag f t‖ : ℂ) ∧
      (‖lag f t‖ = 0 → (lag (adjust w f) (t+1)).im = 0) := by
  have gap (w : ℂ) : Gap (adjust w f) t := by
    intro i r h
    rw [shifted,g _ r h,mul_zero]
  by_cases z : lag f t = 0
  · obtain ⟨w,a,b⟩ := turn_real (lag f (t+1)) (show 0 < t+1 by omega)
    exact ⟨w,a,gap w,by simp [shifted,z],fun _ => by rw [shifted,b,Complex.ofReal_im]⟩
  obtain ⟨w,a,b⟩ := turn_real (lag f t) p
  exact ⟨w,a,gap w,(shifted ..).trans b,fun e => (z (norm_eq_zero.mp e)).elim⟩

end ClockNetwork.LastWindow
