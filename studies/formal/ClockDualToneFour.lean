import Formal.ClockDualToneIrrational

/-!
Use two offsets per channel, separated by a quarter
of that channel's cycle. For each channel the two
squared probability differences sum to the squared
full-curve separation for that channel.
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
variable {δ : ℝ}
variable {n : ℕ}

abbrev Index := Bool × Bool

def ask (r : ℝ) (i : Index) : Bool × ℝ :=
  (i.1,if i.2 then (π/2)/speed r i.1 else 0)

def trace (r β t : ℝ) (f : Bool) :=
  ClockTrials.read (ask r) (data r β t f)

def apart (r β t u : ℝ) (i : Index) :=
  |trace r β t true i - trace r β u false i|

theorem energy (d : 0 < r) (β t u : ℝ) (j : Bool) :
    apart r β t u (j,false)^2 + apart r β t u (j,true)^2 =
      sin (angle (phase r β j ((t+u)/2)))^2 := by
  simp only [apart,trace,ClockTrials.read,ask,Bool.false_eq_true,if_false,if_true,
    difference,add_zero,value]
  rw [mul_add,mul_div_cancel₀ _ (speed_pos d j).ne',sin_add_pi_div_two,
    mul_pow,mul_pow,← mul_add, sq_abs (sin _),sq_abs (sin _),sq_abs (cos _),sin_sq_add_cos_sq,mul_one]

theorem compare (d : 0 < r) (g : ∀ i, apart r β t u i ≤ 2*ε) :
    sin (miss r β ((t+u)/2))^2 ≤ 8*ε^2 := by
  obtain ⟨j,l⟩ := maximum r β ((t+u)/2)
  rw [← l,← energy d]
  apply (add_le_add
    (pow_le_pow_left₀ (abs_nonneg _) (g (j,false)) 2)
    (pow_le_pow_left₀ (abs_nonneg _) (g (j,true)) 2)).trans_eq
  ring

def Good (r β ε : ℝ) :=
  ∃ D : (Index → ℝ) → Bool, ∀ t f z,
    (∀ i, |z i - trace r β t f i| ≤ ε) → D z = f

theorem decode (d : 0 < r) (m : ∀ x, 8*ε^2 < sin (miss r β x)^2) : Good r β ε := by
  refine ⟨fun z => decide (∃ u, ∀ i, |z i - trace r β u true i| ≤ ε),
    fun t f z g => ?_⟩
  cases f
  · refine decide_eq_false fun ⟨u,b⟩ => (m ((u+t)/2)).not_ge
      (compare d (β:=β) (t:=u) (u:=t) (ε:=ε) ?_)
    intro i
    rw [apart,two_mul]
    apply (abs_sub_le _ (z i) _).trans
    rw [abs_sub_comm (trace ..)]
    exact add_le_add (b i) (g i)
  exact decide_eq_true ⟨t,g⟩

end ClockNetwork.DualTone
