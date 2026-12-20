import Formal.ClockFiniteDialOrigin

/-!
Decode a uniform bit from a pair of labels. Use the light directly
at the anchor and reverse the interpretation everywhere else.
Agreement on the lamp marginal fixes the success probability exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {A : Type} [Fintype A]

abbrev Results (A : Type) := A → ZMod 2 → ℝ
def rightAnswer (p : Results A) (q : A) (a b : ZMod 2) :=
  ∑ k, p k (if k=q then a else b)

def success (p n : Results A) (q : A) :=
  (rightAnswer p q 0 1 + rightAnswer n q 1 0)/2

theorem count_right (p : Results A) (q : A) (a b : ZMod 2) :
    rightAnswer p q a b = (∑ k, p k b) + (p q a - p q b) := by
  have e (k : A) : p k (if k=q then a else b) =
      p k b + (if k=q then p q a - p q b else 0) := by
    by_cases h : k=q <;> simp [h]
  simp only [rightAnswer,e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem decode {p n : Results A} {r : A → ℝ} (q : A) (g : ∑ k, r k = 1)
    (a : ∀ k, ∑ m, p k m = r k) (b : ∀ k, ∑ m, n k m = r k)
    (h : ∀ m, ∑ k, p k m = ∑ k, n k m)
    (y : p q 0 = r q) (z : n q 0 = 0) :
    success p n q = 1/2 + r q := by
  have l : (univ : Finset (ZMod 2)) = {0,1} := by decide
  have f : (∑ k, p k 0) + (∑ k, p k 1) = 1 := by
    rw [← sum_add_distrib,← g]
    exact sum_congr rfl fun k _ => by simpa [l] using a k
  have i := a q
  have j := b q
  simp [l] at i j
  rw [success,count_right,count_right,← h 0]
  linarith only [f,i,j,y,z]

end ClockNetwork.FiniteDial
