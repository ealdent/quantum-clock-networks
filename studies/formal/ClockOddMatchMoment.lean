import Formal.ClockOddPeakStrength

/-!
Two finite laws agree exactly if their moments agree through the size of their combined support minus one. The laws may be indexed by different finite sets and have repeated energies.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMatch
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

def gap (p : X → ℝ) (q : Y → ℝ) : X ⊕ Y → ℝ := Sum.elim p (-q)
def levels (f : X → ℝ) (g : Y → ℝ) : X ⊕ Y → ℝ := Sum.elim f g

theorem gap_moment (p f : X → ℝ) (q g : Y → ℝ) (n : ℕ) :
    OddLag.moment (gap p q) (levels f g) n =
      OddLag.moment p f n - OddLag.moment q g n := by
  simp [OddLag.moment,Fintype.sum_sum_type,gap,levels,sub_eq_add_neg]

theorem gap_mass (p f : X → ℝ) (q g : Y → ℝ) (a : ℝ) :
    OddLag.mass (gap p q) (levels f g) a = OddLag.mass p f a - OddLag.mass q g a := by
  simp [OddLag.mass,sum_filter,Fintype.sum_sum_type,gap,levels,sub_eq_add_neg]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem determine (h : ∀ n < (OddLag.active (gap p q) (levels f g)).card,
    OddLag.moment p f n = OddLag.moment q g n) : OddLag.mass p f = OddLag.mass q g := by
  funext a
  rw [← sub_eq_zero,← gap_mass]
  exact OddLag.isolate (fun j b => by rw [gap_moment,h j b,sub_self]) a

theorem finite (h : ∀ n < Fintype.card X + Fintype.card Y,
    OddLag.moment p f n = OddLag.moment q g n) : OddLag.mass p f = OddLag.mass q g := by
  apply determine
  intro n b
  have v := b.trans_le (OddLag.size _ _)
  rw [Fintype.card_sum] at v
  exact h n v

end ClockNetwork.OddMatch
