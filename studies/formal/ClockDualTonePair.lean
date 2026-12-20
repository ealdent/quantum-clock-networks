import Formal.ClockDualToneRational

/-!
Two calibrated binary channels with angular frequencies
1 and r, with relative phase β. The first channel defines
the phase origin. Both use the same shift and sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}

def speed (r : ℝ) (j : Bool) := if j then r else 1
def phase (r β : ℝ) (j : Bool) (s : ℝ) :=
  speed r j*s + if j then β else 0
def chance (x : ℝ) := (1+cos x)/2
def pair (r β : ℝ) : Table Bool := fun j s => chance (phase r β j s)
def data (r β t : ℝ) (f : Bool) := SpectralDirection.offset (pair r β) t f

theorem valid (r β : ℝ) : Valid (pair r β) := by
  intro j s
  unfold pair chance
  exact ⟨by linarith [neg_one_le_cos (phase r β j s)],
    by linarith [cos_le_one (phase r β j s)]⟩

theorem speed_pos (d : 0 < r) (j : Bool) : 0 < speed r j := by
  cases j <;> simp [speed,d]

theorem difference (r β t u s : ℝ) (j : Bool) :
    |data r β t true j s - data r β u false j s| =
      |sin (phase r β j ((t+u)/2))| * |sin (speed r j*((t-u)/2+s))| := by
  simp only [data,SpectralDirection.offset,pair,chance,if_true,Bool.false_eq_true,if_false]
  have w : ∀ x y : ℝ, |(1+cos x)/2-(1+cos y)/2| =
      |sin ((x+y)/2)| * |sin ((x-y)/2)| := by
    intro x y
    rw [show (1+cos x)/2-(1+cos y)/2 = (cos x-cos y)/2 by ring,cos_sub_cos,
      show ∀ a b : ℝ, -2*a*b/2 = -(a*b) from fun _ _ => by ring,abs_neg,abs_mul]
  rw [w]
  have a : (phase r β j (t+s)+phase r β j (u+ -s))/2 =
      phase r β j ((t+u)/2) := by unfold phase; ring
  have b : (phase r β j (t+s)-phase r β j (u+ -s))/2 =
      speed r j*((t-u)/2+s) := by unfold phase; ring
  rw [a,b]

theorem angle_phase (r β x : ℝ) (j : Bool) :
    angle (phase r β j x) ≤ miss r β x := by
  cases j
  · simp [phase,speed,miss]
  exact le_max_right ..

theorem maximum (r β x : ℝ) :
    ∃ j, angle (phase r β j x) = miss r β x := by
  rcases le_total (angle x) (angle (r*x+β)) with l|l
  · exact ⟨true,(max_eq_right l).symm⟩
  exact ⟨false,by simp [phase,speed,miss,max_eq_left l]⟩

theorem increasing {a b : ℝ} (x : a ∈ Set.Icc 0 (π/2)) (y : b ∈ Set.Icc 0 (π/2))
    (g : a ≤ b) : sin a ≤ sin b := by
  have f : -(π/2) ≤ (0:ℝ) := by linarith [pi_pos]
  exact strictMonoOn_sin.monotoneOn ⟨f.trans x.1,x.2⟩ ⟨f.trans y.1,y.2⟩ g

theorem cap (r β t u s : ℝ) (j : Bool) :
    |data r β t true j s - data r β u false j s| ≤ sin (miss r β ((t+u)/2)) := by
  rw [difference]
  apply (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
  rw [← value]
  exact increasing (angle_range _) (miss_range ..) (angle_phase ..)

theorem peak (d : 0 < r) (β t u : ℝ) :
    ∃ j s, |data r β t true j s - data r β u false j s| =
      sin (miss r β ((t+u)/2)) := by
  obtain ⟨j,l⟩ := maximum r β ((t+u)/2)
  refine ⟨j,(π/2)/speed r j - (t-u)/2,?_⟩
  rw [difference,← value,l,add_sub_cancel,mul_div_cancel₀ _ (speed_pos d j).ne',
    sin_pi_div_two,abs_one,mul_one]

end ClockNetwork.DualTone
