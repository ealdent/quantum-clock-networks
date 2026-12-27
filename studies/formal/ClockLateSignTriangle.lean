import Formal.ClockLateSignSilent

/-!
A nonreal triangle within the observation window precludes every matching choice of local phases. Its two legs may have different lengths.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

def triangle (f : ℕ → X → ℂ) (i j : ℕ) :=
  lag f i * lag f j * conj (lag f (i+j))

theorem edges (u : Orbit f) (i j : ℕ) :
    triangle f i j = dot (f 0) (f i) * dot (f i) (f (i+j)) * dot (f (i+j)) (f 0) := by
  rw [triangle,stationary u]
  unfold SignWindow.lag
  rw [dual]

theorem invariant (u : Orbit f) (v : Orbit g) (k : Initial m f g c)
    (q : i+j < m) : triangle f i j = triangle g i j := by
  have p (l : ℕ) : conj (c l) * c l = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,k.1,Complex.ofReal_one]
  rw [edges u,edges v,show dot (f 0) (f i) = _ from k.2 0 (by omega) i (by omega),
    show dot (f i) (f (i+j)) = _ from k.2 i (by omega) _ q,
    show dot (f (i+j)) (f 0) = _ from k.2 _ q 0 (by omega)]
  linear_combination
    (dot (g 0) (g i) * dot (g i) (g (i+j)) * dot (g (i+j)) (g 0)) *
      (conj (c i) * c i * conj (c (i+j)) * c (i+j) * p 0 +
       conj (c (i+j)) * c (i+j) * p i + p (i+j))

theorem reversed (e : Mirror f g) (i j : ℕ) : triangle g i j = conj (triangle f i j) := by
  simp only [triangle,SignWindow.lag,e _,map_mul]

theorem reveal (u : Orbit f) (v : Orbit g) (e : Mirror f g) (q : i+j < m)
    (h : (triangle f i j).im ≠ 0) : Window f g m := by
  by_contra s
  obtain ⟨c,k⟩ := (phase_match u v).mp s
  have r := congrArg Complex.im ((invariant u v k q).trans (reversed e i j))
  rw [Complex.conj_im] at r
  exact h (by linarith)

end ClockNetwork.LateSign
