import Formal.ClockSeparableClockEnsemble

/-!
All sensitivity of this fixed apparatus is carried by the
diagonal amplitudes of the joint input. A phase shift twists
these four entries before one logical bit is tested.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SeparableClock
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead BinaryStates Selection Witness DualTone ClockTrials
open scoped ComplexConjugate
variable {r s u β t δ ε : ℝ} {p q n : ℕ} {f j : Bool}
variable {I : Type} [Fintype I] {ρ : Mat Joint}

def code (v : Joint → ℂ) (i : Site) := v (i,i)
def move (r s : ℝ) (w : Site → ℂ) (i : Site) := spin (energy r i*s) * w i

theorem extract (v : Joint → ℂ) : back encode v = code v := by
  funext i
  change dot (encode (Meter.ket i)) v = v (i,i)
  simp [ToneRead.diagonal,Meter.ket]

theorem signal (r s : ℝ) (j : Bool) (v : Joint → ℂ) :
    mean (detector r j s) v = mean (projector j) (move r s (code v)) := by
  have h : back encode (twist r s v) = move r s (code v) := by
    rw [extract]
    funext i
    exact action ..
  rw [mean,ToneRead.detector,pull_form,ToneRead.test,Stationary.lifted_form,h]
  rfl

theorem average (v : Bool → ℂ) (i : Bool) :
    yes v i = (v false + v true) / 2 := by
  have a : spin 0 = 1 := by simp [spin,rotation]
  have d : (↑(Real.sqrt 2):ℂ)^2 = 2 := by rw [← Complex.ofReal_pow]; norm_num
  rw [ToneRead.yes,outer_apply,Pi.smul_apply,smul_eq_mul]
  simp only [dot,Fintype.sum_bool,ToneRead.bit,ite_self,a,map_div₀,map_one,Complex.conj_ofReal]
  rw [← d]
  ring

theorem moved_weight (r s : ℝ) (w : Site → ℂ) : weight (move r s w) = weight w := by
  simp [weight,move,Complex.normSq_eq_norm_sq,unit]

end ClockNetwork.SeparableClock
