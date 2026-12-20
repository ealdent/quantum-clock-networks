import Formal.ClockToneReadDisk

/-!
Two probability coordinates per channel estimate a
complex phase without estimating the origin. The same
construction works for either sign of the dial.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real DualTone ClockTrials
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}
variable {w : Index → ℝ}

def vector (w : Index → ℝ) (j : Bool) : ℂ :=
  ⟨2*w (j,false)-1,1-2*w (j,true)⟩

def signed (f : Bool) (a : ℝ) := if f then a else -a

theorem exact_vector (d : 0 < r) (β t : ℝ) (f j : Bool) :
    vector (trace r β t f) j = spin (signed f (phase r β j t)) := by
  have a := mul_div_cancel₀ (π/2) (speed_pos d j).ne'
  apply Complex.ext
  · rw [(components _).1]
    cases f <;> simp [vector,trace,ClockTrials.read,ask,data,SpectralDirection.offset,
      pair,DualTone.chance,signed] <;> ring
  rw [(components _).2]
  cases f
  · have l : phase r β j (t+ -((π/2)/speed r j)) = phase r β j t - π/2 := by
      unfold DualTone.phase
      rw [mul_add,mul_neg,a];ring
    simp only [vector,trace,ClockTrials.read,ask,data,SpectralDirection.offset,pair,DualTone.chance,
      if_true,Bool.false_eq_true,if_false,l,cos_sub_pi_div_two,signed,sin_neg]
    ring
  have l : phase r β j (t+(π/2)/speed r j) = phase r β j t + π/2 := by
    unfold DualTone.phase
    rw [mul_add,a];ring
  simp only [vector,trace,ClockTrials.read,ask,data,SpectralDirection.offset,pair,DualTone.chance,
    if_true,l,cos_add_pi_div_two,signed]
  ring

theorem vector_bound {v : Index → ℝ} (b : ∀ i, |w i - v i| ≤ ε) (j : Bool) :
    ‖vector w j-vector v j‖^2 ≤ 8*ε^2 := by
  have g (i : Index) : (w i-v i)^2 ≤ ε^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (b i) 2
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  simp only [vector]
  linarith [g (j,true),g (j,false)]

theorem approximate (d : 0 < r) (l : δ ∈ Set.Icc (0:ℝ) (π/2)) (m : 0 < δ)
    (a : ∀ i, |w i - trace r β t f i| ≤ sin δ / 3) (j : Bool) :
    ∃ ρ e : ℝ, 0 < ρ ∧ |e| < δ ∧
      vector w j = (ρ:ℂ)*spin (signed f (phase r β j t) + e) := by
  apply disk l
  rw [← exact_vector d]
  have p := DualTone.positive l m
  nlinarith [sq_pos_of_pos p,vector_bound a j]

end ClockNetwork.ToneRead
