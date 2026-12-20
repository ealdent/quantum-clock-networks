import Formal.ClockOddBendSplit

/-!
Centering removes only a common phase. The physically optimal score at a given total span is strictly above chance at every interior split and uniquely maximal at equal spacing for all sufficiently small spans.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddBend
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open scoped ComplexConjugate Matrix
open Filter Topology
open UnitaryClock (Model)
open OddLag (First center)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {p q f g : X → ℝ} {n k j m : ℕ} {s t a b c u v : ℝ}
variable {A B : ℝ × ℝ → ℂ} {R L : ℝ → ℝ} {z : ℂ}

def value (C : Model U) (x : X → ℂ) (s u : ℝ) := OddScore.score C x u (s-u) 1

theorem translate (p f : X → ℝ) (s u : ℝ) :
    OddPower.triangle p f u (s-u) 1 = split p (center p f) s u := by
  have a : OddLag.phase p f u * OddLag.phase p f (s-u) = OddLag.phase p f s := by
    rw [OddLag.phase,OddLag.phase,OddLag.phase,← ToneRead.add,← mul_add,add_sub_cancel]
  rw [OddPower.triangle,mul_one,mul_one,mul_one,add_sub_cancel,
    OddLag.centered_wave p f u,OddLag.centered_wave p f (s-u),OddLag.centered_wave p f s,
    map_mul,mul_mul_mul_comm (OddLag.phase _ _ u),a,mul_mul_mul_comm (OddLag.phase _ _ s),
    Complex.mul_conj,OddLag.unit_phase,Complex.ofReal_one,one_mul,split]

theorem score (C : Model U) (x : X → ℂ) (s u : ℝ) :
    value C x s u = 1/2 +
      |(split (OddLag.weight C x) (center (OddLag.weight C x) C.F) s u).im|/Real.sqrt 3 := by
  rw [value,OddScore.score,translate,OddScore.points]

theorem actual (C : Model U) (e : dot x x = 1) (s u : ℝ) :
    OddScore.Optimal C x ![0,u,s] (value C x s u) := by
  have a : OddPower.dates (OddPower.three u (s-u)) 1 = ![0,u,s] := by
    funext i
    fin_cases i <;> simp [OddPower.dates,OddPower.three]
  rw [value,← a]
  exact OddScore.physical C e _ _ _

theorem uniform (e : dot x x = 1) (a : ¬ OddLag.Balanced C x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ u, 0 < u → u < s → 1/2 < value C x s u ∧
      (u ≠ s/2 → value C x s u < value C x s (s/2)) := by
  obtain ⟨k,h⟩ := OddLag.first.mp a
  have w := OddLag.normalized C e
  have r := (OddLag.range h (OddLag.centered C.F w)).1
  obtain _|l := k
  · omega
  filter_upwards [concave h w] with s b
  intro u i j
  rw [score,score]
  constructor
  · have g := interior w b i j
    have t := right_ne_zero_of_mul (ne_of_gt g)
    exact lt_add_of_pos_right _ (div_pos (abs_pos.mpr t) (by positivity))
  intro q
  rw [add_lt_add_iff_left]
  exact div_lt_div_of_pos_right (peak w b i j q) (by positivity)

end ClockNetwork.OddBend
