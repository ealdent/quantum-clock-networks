import Formal.ClockOddMatchOnly

/-!
If two centered laws are different, their first moment mismatch lies between order two and one below the combined support size. The weights need only be normalized in this algebraic step.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First mass)
open OddPeak (cosLevels harmonicSum Quiet)
open Real (cos sin arccos)
open scoped Real ComplexConjugate
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f θ : X → ℝ} {q g φ : Y → ℝ}
variable {k j n m : ℕ} {R : ℝ}
open UnitaryClock (Model)
variable {U : Mat X} {C : Model U} {x y : X → ℂ}
variable {a t : ℝ} {z w : ℂ}

structure Mismatch (p f : X → ℝ) (q g : Y → ℝ) (n : ℕ) : Prop where
  lower : ∀ j < n, OddLag.moment p f j = OddLag.moment q g j
  differs : OddLag.moment p f n ≠ OddLag.moment q g n

theorem first (h : OddLag.mass p f ≠ OddLag.mass q g) :
    ∃ n, Mismatch p f q g n := by
  have b : ∃ n, OddLag.moment p f n ≠ OddLag.moment q g n := by
    by_contra! r
    exact h (OddMatch.determine fun j _ => r j)
  exact ⟨Nat.find b,fun j a => not_not.mp (Nat.find_min b a),Nat.find_spec b⟩

theorem lower (h : Mismatch p f q g n) (u : ∑ i, p i = 1) (v : ∑ i, q i = 1)
    (s : OddLag.Centered p f) (r : OddLag.Centered q g) :
    2 ≤ n := by
  by_contra! w
  interval_cases n
  · exact h.differs (by simp [OddLag.moment,u,v])
  exact h.differs (s.trans r.symm)

theorem size (h : Mismatch p f q g n) :
    n < (OddLag.active (OddMatch.gap p q) (OddMatch.levels f g)).card := by
  by_contra! b
  have w := OddMatch.determine (fun j r => h.lower j (lt_of_lt_of_le r b))
  exact h.differs (OddMatch.agree w n)

theorem bound (h : Mismatch p f q g n) :
    n < Fintype.card X + Fintype.card Y := by
  have r := (size h).trans_le (OddLag.size _ _)
  rwa [Fintype.card_sum] at r

end ClockNetwork.OddProbe
