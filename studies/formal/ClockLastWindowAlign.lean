import Formal.ClockLastWindowReal

/-!
Transfer a phase matching rule for the model to an arbitrary pair of mirror orbits. Losing the common step phase has no effect on any selected list of rays.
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

def Align (F c : ℕ → ℂ) (m : ℕ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧
    ∀ i j, i+j < m → F j = conj (c i) * c (i+j) * conj (F j)

def remove (w : ℂ) (c : ℕ → ℂ) (i : ℕ) := conj (w^i)^2 * c i

theorem transform (k : Complex.normSq w = 1) (c : ℕ → ℂ) (i j : ℕ) :
    conj (remove w c i) * remove w c (i+j) =
      conj (w^j)^2 * (conj (c i) * c (i+j)) := by
  simp only [remove,map_mul,map_pow,starRingEnd_self_apply,pow_add]
  have e := cancel k i
  rw [map_pow] at e
  linear_combination (conj w ^ j)^2 * (conj (c i) * c (i+j)) *
    ((conj w)^i * w^i + 1) * e

theorem pull (k : Complex.normSq w = 1) {u r : ℂ} (i : ℕ)
    (e : w^i * u = r * conj (w^i * u)) :
    u = (conj (w^i)^2 * r) * conj u := by
  rw [map_mul] at e
  linear_combination conj (w^i) * e - u * (cancel k i)

theorem Coordinates.align (h : Coordinates f n w a b z) (v : Orbit g) (r : Mirror f g)
    (p : Align (echo n a b z) c m) : Initial m f g (remove w c) := by
  have e (i j : ℕ) (q : i+j < m) : Agrees f g (remove w c) i (i+j) := by
    have t := p.2 i j q
    rw [← h.lags] at t
    rw [lag_eq h.source v,show lag g j = conj (lag f j) from r 0 j,transform h.phase]
    exact pull h.phase j t
  refine ⟨fun i => ?_,?_⟩
  · simp only [remove,map_mul,map_pow,Complex.normSq_conj,h.phase,p.1,one_pow,mul_one]
  intro i l j y
  rcases le_total i j with d|d
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
    exact e _ _ y
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
  exact other (e _ _ l)

end ClockNetwork.LastWindow
