import SplitWeakGNS
import HJWeakModes

/-! # Oscillating smooth lapse tests in the minimal Gaussian dilation -/

noncomputable section
namespace ADM.Split.Finite.GNS
open TorusSpace Filter Finset UniformSpace
open Moment (variance V)
open scoped InnerProductSpace ComplexConjugate Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


/-- The smooth sine mode in coordinate zero. -/
def w (n : ℕ) : R := Quantum.HJ.mode n

theorem w_eval (n : ℕ) (x : Point) :
    eval x (w n) = Real.sin ((n:ℝ) * x 0) := Quantum.HJ.mode_eval n x

theorem avg_wave (a : R) :
    Tendsto (fun n => avg (a * w n)) atTop (𝓝 0) :=
  Quantum.HJ.Oscillation.weak_mode a

theorem avg_wave_sq (a : R) :
    Tendsto (fun n => avg (a * (w n * w n))) atTop (𝓝 (avg a / 2)) := by
  rw [show avg a / 2 = (1/2:ℝ) * avg a by ring]
  exact Quantum.HJ.Oscillation.weak_square a

/-- A fixed test density can be retained when comparing two envelopes. -/
theorem avg_wave_pair (a b c : R) :
    Tendsto (fun n => avg (a * ((b * w n) * (c * w n)))) atTop (𝓝 (avg (a * (b*c)) / 2)) := by
  refine (avg_wave_sq (a * (b*c))).congr' (Eventually.of_forall fun n => ?_)
  apply congrArg avg
  ring

theorem wave_variance (a : R) :
    WeakVariance atTop (fun n => a * w n) (variance a / 2) := by
  rw [weakVariance_iff]
  constructor
  · have h := (avg_wave_sq (a*a)).const_mul V
    rw [←mul_div_assoc] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change V * avg (a*a * (w n*w n)) = V * avg (a*w n * (a*w n))
    rw [show a*a * (w n*w n) = a*w n * (a*w n) by ring]
  intro g
  simpa only [mul_right_comm a g] using avg_wave (a*g)

theorem wave_weak (a : R) (x y : K) :
    Tendsto (fun n => ⟪x,T (a * w n) y⟫_ℂ) atTop
      (𝓝 ((Real.exp (-variance a / 4):ℂ) * ⟪x,y⟫_ℂ)) := by
  rw [show -variance a / 4 = -(variance a / 2) / 2 by ring]
  exact (wave_variance a).weak x y

#print axioms w
#print axioms w_eval
#print axioms avg_wave
#print axioms avg_wave_sq
#print axioms avg_wave_pair
#print axioms wave_variance
#print axioms wave_weak

end ADM.Split.Finite.GNS
