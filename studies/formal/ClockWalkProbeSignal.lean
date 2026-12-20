import Formal.ClockWalkProbeGates
import Formal.ClockRayFrameMatch

/-!
The home ray is moved by every nonempty reduced product. A computational-basis measurement after processing such a word clicks with probability at least 5 to the negative word length.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}
variable {E : Type} {M : E → Mat Bit} {u v : List E} {n : ℕ}

def Detects (M : E → Mat Bit) (k : ℕ) :=
  ∀ w : List E, Reduced w → w ≠ [] →
    1 ≤ (5:ℝ)^(k*w.length) * Complex.normSq (act M w home 1)

theorem weight_scale : Complex.normSq scale = 5 := by
  rw [scale,Complex.normSq_ofReal,Real.mul_self_sqrt (by norm_num)]

theorem signal : Detects gate 1 := by
  rintro (_|⟨i,l⟩) h b
  · exact (b rfl).elim
  have g := lower h
  rw [scaled,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,weight_scale] at g
  rwa [one_mul]

theorem click (h : Detects M n) (r : Reduced u) (b : u ≠ []) :
    1/(5:ℝ)^(n*u.length) ≤ Complex.normSq (act M u home 1) :=
  (div_le_iff₀' (by positivity)).mpr (h u r b)

theorem nontrivial (h : Detects M n) (r : Reduced u) (b : u ≠ []) :
    act M u home 1 ≠ 0 := by
  intro z
  have w := h _ r b
  rw [z,map_zero,mul_zero] at w
  exact one_pos.not_ge w

theorem preserve (h : ∀ i, BasisChange (M i)) (u : List E) (x y : Qubit) :
    dot (act M u x) (act M u y) = dot x y := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [act,act,RayFrame.preserve (h a),ih]

theorem normalized (h : ∀ i, BasisChange (M i)) (u : List E) :
    dot (act M u home) (act M u home) = 1 := by
  rw [preserve h]
  simp [dot,home,Fin.sum_univ_two]

end ClockNetwork.WalkProbe
