import Formal.ClockLastWindowSilent

/-!
Full equality case of the universal length bound, with a directly observable overlap test and its equivalent threshold at every prefix length.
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

theorem classification (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ t+1) (p : 0 < t) :
    Delayed f g t ↔ Witness f t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  constructor
  · intro a
    have q := required u v h a
    exact ⟨q,fun e => adverse (forever u v r h q e) _ a.2⟩
  rintro ⟨q,e⟩
  exact ⟨early u v r h q,LateSign.reveal u v r (by omega) e⟩

theorem clock (h : BasisChange U) (e : dot x x = 1)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) :
    let t := d-1
    let F := lag (SignWindow.run U x)
    (¬Direction U x (2*t) ∧ Direction U x (2*t+1)) ↔
      (∀ k, 0 < k → k < t → F k = 0) ∧ (F t ^ 2 * conj (F (2*t))).im ≠ 0 := by
  dsimp only
  have c := classification (SignWindow.clock h e) (opposite h e) (mirror h e)
    (t:=d-1) (by omega) (by omega)
  simpa only [Delayed,Direction,Witness,Gap,triangle,pow_two,two_mul] using c

theorem threshold (h : BasisChange U) (e : dot x x = 1)
    (d₀ : Fintype.card X = d) (p : 2 ≤ d) :
    (∀ m, Direction U x m ↔ 2*d-1 ≤ m) ↔ Witness (SignWindow.run U x) (d-1) := by
  rw [← classification (SignWindow.clock h e) (opposite h e) (mirror h e)
    (by omega) (by omega),cutoff (SignWindow.clock h e) (opposite h e),
    show 2*(d-1)+1 = 2*d-1 by omega]
  rfl

theorem dichotomy (u : Orbit f) (v : Orbit g) (r : Mirror f g)
    (h : Fintype.card X ≤ t+1) (p : 0 < t) (q : Gap f t) :
    RayFrame.Same f g ↔ (triangle f t t).im = 0 := by
  constructor
  · intro s
    by_contra a
    exact adverse s _ ((classification u v r h p).mpr ⟨q,a⟩).2
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact forever u v r h q

end ClockNetwork.LastWindow
