import Formal.ClockLampMirrorClock

/-!
Elementary real calculus for a Bernoulli exponential
moment. All endpoint probabilities are included.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampTrials
open Readout Resonance Register Offset Apparatus Grouped

open Set Real
variable {p x : ℝ}

def moment (p x : ℝ) := 1 - p + p * exp x
def tilted (p x : ℝ) := p * exp x / moment p x

theorem pos (w : p ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < moment p x := by
  rcases w.1.eq_or_lt with d | d
  · simp [moment,← d]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr w.2) (mul_pos d (exp_pos _))

theorem dm (p x : ℝ) : HasDerivAt (moment p) (p * exp x) x := by
  exact ((hasDerivAt_exp x).const_mul p).const_add (1-p)

theorem dt (w : p ∈ Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (tilted p) (tilted p x * (1-tilted p x)) x := by
  have h := (pos w x).ne'
  have e : tilted p x * (1-tilted p x) =
      (p * exp x * moment p x - p * exp x * (p * exp x)) / (moment p x)^2 := by
    unfold tilted
    field_simp
  rw [e]
  exact ((hasDerivAt_exp x).const_mul p).div (dm p x) h

def slope (p x : ℝ) := p + x/4 - tilted p x

theorem increasing (w : p ∈ Icc (0:ℝ) 1) : Monotone (slope p) := by
  have h (x : ℝ) : HasDerivAt (slope p) (1/4 - tilted p x * (1-tilted p x)) x :=
    (((hasDerivAt_id' x).div_const 4).const_add p).sub (dt w x)
  apply monotone_of_deriv_nonneg (fun x => (h x).differentiableAt)
  intro x
  rw [(h x).deriv]
  nlinarith [sq_nonneg (tilted p x - 1/2)]

end ClockNetwork.LampTrials
