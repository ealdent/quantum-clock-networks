import Formal.ClockOddLagReflection

/-!
Center the levels. In the asymmetric case a first nonzero odd moment exists, with order between 3 and twice the number of occupied radii minus one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddLag
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ToneRead (spin)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {p q f g : X → ℝ} {s : Finset ℝ} {m n k : ℕ} {u v a t : ℝ}

def mean (p f : X → ℝ) := ∑ i, p i * f i
def center (p f : X → ℝ) (i : X) := f i - mean p f
def Centered (p f : X → ℝ) := moment p f 1 = 0

theorem centered (f : X → ℝ) (h : ∑ i, p i = 1) : Centered p (center p f) := by
  simp only [Centered,moment,center,pow_one,mul_sub,sum_sub_distrib,← sum_mul,h,one_mul,
    mean,sub_self]

structure First (p f : X → ℝ) (k : ℕ) : Prop where
  vanish : ∀ j < k, moment p f (2*j+1) = 0
  nonzero : moment p f (2*k+1) ≠ 0

theorem first : ¬ Symmetric p f ↔ ∃ k, First p f k := by
  constructor
  · intro g
    have t : ∃ k, moment p f (2*k+1) ≠ 0 := by
      by_contra! e
      exact g (symmetric (fun k _ => e k))
    exact ⟨Nat.find t,fun j b => not_not.mp (Nat.find_min t b),Nat.find_spec t⟩
  rintro ⟨k,h⟩ e
  exact h.nonzero (odd_zero e k)

theorem determinate (h : First p f k) (g : First p f m) : k=m := by
  rcases lt_trichotomy k m with b|e|b
  · exact (h.nonzero (g.vanish _ b)).elim
  · exact e
  exact (g.nonzero (h.vanish _ b)).elim

theorem bound (h : First p f k) : k < (radii p f).card := by
  by_contra! b
  exact first.mpr ⟨k,h⟩ (symmetric (fun j r => h.vanish j (lt_of_lt_of_le r b)))

theorem range (h : First p f k) (e : Centered p f) :
    1 ≤ k ∧ 2*k+1 < 2*(radii p f).card ∧ 2*k+1 < 2*Fintype.card X := by
  have w : k ≠ 0 := by
    intro q
    subst k
    exact h.nonzero e
  have j := bound h
  have t : (radii p f).card ≤ Fintype.card X := size _ _
  omega

end ClockNetwork.OddLag
