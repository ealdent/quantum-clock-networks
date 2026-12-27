import Formal.ClockGridLawReflection

/-!
A grid that works for every source on the modeled energy range. It can be shrunk to fit any prescribed positive window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (center)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}
open UnitaryClock (Model)
open UnitaryAverage (BasisChange)
open BinaryStates Selection
open RelativeClock (mark)
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ} {a s : ℝ}
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

def dates (t : ℝ) (k : ℕ) : Fin 3 → ℝ := ![0,t,(k+1:ℝ)*t]

def Safe (t : ℝ) (n : ℕ) := 0 < t ∧ (n:ℝ)*t ≤ 1/4

omit [Fintype X] in
theorem short (e : UnitaryClock.Levels f) (h : Safe t n) : Short f t n := by
  intro j b i
  have w : (j:ℝ)*t ≤ 1/4 := (mul_le_mul_of_nonneg_right
    (show (j:ℝ) ≤ n by exact_mod_cast b) h.1.le).trans h.2
  have r := mul_le_mul_of_nonneg_left w (e i).1
  rw [abs_of_nonneg (mul_nonneg (e i).1 (mul_nonneg (Nat.cast_nonneg _) h.1.le))]
  linarith [(e i).2]

theorem window (n : ℕ) (p : 0 < s) :
    ∃ t, Safe t n ∧ (n:ℝ)*t ≤ s := by
  let u := min s (1/4)
  have a : 0 < u := lt_min p (by norm_num)
  let t := u / ((n:ℝ)+1)
  have b : 0 < t := by unfold t; positivity
  have w : (n:ℝ)*t ≤ u := by
    have j : ((n:ℝ)+1)*t = u := mul_div_cancel₀ _ (by positivity)
    linarith
  exact ⟨t,⟨b,w.trans (min_le_right _ _)⟩,w.trans (min_le_left _ _)⟩

theorem placement (p : 0 < t) (i : 0 < k) (b : k < n) :
    TwinMinimum.Short (n*t) (dates t k) := by
  refine ⟨t,((k:ℝ)+1)*t,p,?_,?_,rfl⟩
  · nlinarith [show 0 < (k:ℝ) by exact_mod_cast i]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) p.le

theorem edge (C : Model U) (x : X → ℂ) (t : ℝ) (k : ℕ) :
    OddScore.edge (ShellSign.list C x (dates t k)) = profile (OddLag.weight C x) C.F t k := by
  rw [dates,OddMeter.identity,centered]

theorem criterion (C : Model U) (e : dot x x = 1) (b : 0 < n) (r : Fintype.card X ≤ n)
    (h : Safe t n) :
    ¬ OddLag.Balanced C x ↔ ∃ k, 0 < k ∧ k < n ∧ mark C x (dates t k) ≠ 0 := by
  simp only [OddLag.Balanced,symmetric (OddLag.normalized C e) (OddLag.nonnegative C x)
    h.1 b (short C.bounded h) r,RelativeClock.mark,edge]
  push Not
  rfl

end ClockNetwork.GridLaw
