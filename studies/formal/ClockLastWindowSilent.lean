import Formal.ClockLastWindowAlign

/-!
The model masks every prefix short of the endpoint. A zero endpoint triangle masks every length. The same claims therefore hold without a prescribed basis, even for unused dimensions.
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

theorem early_model (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (p : m ≤ 2*(n+1)) : Align (echo n a b z) (LateSign.correction (n+1) z) m := by
  have a₀ := LateSign.phases h k p
  refine ⟨a₀.1,fun i j r => ?_⟩
  have b₀ := (lag_eq (LateSign.source n h k)
    (opposite (LateSign.valid n h k) (LateSign.ready n))).mp
      (a₀.2 i (by omega) (i+j) r)
  rw [backwards] at b₀
  exact b₀

theorem silent_model (h : a^2+b^2=1) (k : Complex.normSq z = 1)
    (e : conj (z^(n+1)) = z^(n+1)) (m : ℕ) :
    Align (echo n a b z) (fun i => (z^2)^i) m := by
  refine ⟨fun i => by rw [map_pow,map_pow,k,one_pow,one_pow],fun i j _ => ?_⟩
  dsimp only
  rw [pow_add,← mul_assoc,cancel (by rw [map_pow,k,one_pow] : Complex.normSq (z^2) = 1),
    one_mul]
  exact real_lags h k e j

theorem early (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ n+2) (q : Gap f (n+1)) : ¬Window f g (2*(n+1)) := by
  obtain ⟨_,_,_,_,c⟩ := model u h q
  exact (phase_match u v).mpr ⟨_,c.align v r
    (early_model c.law.norm c.law.unit le_rfl)⟩

theorem forever (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ n+2) (q : Gap f (n+1))
    (e : (triangle f (n+1) (n+1)).im = 0) : RayFrame.Same f g := by
  obtain ⟨_,_,_,_,c⟩ := model u h q
  by_contra a₀
  have j := (SignWindow.universal u v h (by omega)).mpr a₀
  exact (phase_match u v).mpr ⟨_,c.align v r
    (silent_model c.law.norm c.law.unit (c.real_phase e) _)⟩ j

end ClockNetwork.LastWindow
