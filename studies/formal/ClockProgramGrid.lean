import Formal.ClockProgramSuccess

/-!
A rectangular grid in a fixed coordinate chart. The chart is rescaled
to the unit cube. Overlaps of the open success regions are impossible,
even for estimates that are exactly on a cell boundary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
variable {ν n m : ℕ} {δ : ℝ}

abbrev Grid (ν n : ℕ) := Fin ν → Fin (n+1)

def point (δ : ℝ) (i : Grid ν n) (k : Fin ν) : ℝ := δ * (i k).val
def near (δ : ℝ) (x y : Fin ν → ℝ) := ∀ k, |x k - y k| < δ / 2
def loss (x y : Fin ν → ℝ) := ∑ k, (x k - y k)^2

theorem inside (h : 0 < δ) (e : δ * n ≤ 1) (i : Grid ν n) (k : Fin ν) :
    point δ i k ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨mul_nonneg h.le (Nat.cast_nonneg _),le_trans (mul_le_mul_of_nonneg_left ?_ h.le) e⟩
  exact_mod_cast Nat.le_of_lt_succ (i k).isLt

theorem separate (δ : ℝ) (h : 0 < δ) {y : Fin ν → ℝ} {i j : Grid ν n}
    (u : near δ (point δ i) y) (v : near δ (point δ j) y) : i = j := by
  have a {s t : Grid ν n} (hs : near δ (point δ s) y) (ht : near δ (point δ t) y)
      (k : Fin ν) : (t k).val ≤ (s k).val := by
    by_contra! l
    have p : ((s k).val:ℝ) + 1 ≤ ((t k).val:ℝ) := by exact_mod_cast l
    have r := mul_le_mul_of_nonneg_left p h.le
    have g := (abs_lt.mp (hs k)).1
    have f := (abs_lt.mp (ht k)).2
    unfold point at *
    linarith
  exact funext fun k => Fin.ext (le_antisymm (a v u k) (a u v k))

theorem missed {x y : Fin ν → ℝ} (f : ¬ near δ x y) (g : 0 < δ) :
    (δ/2)^2 ≤ loss x y := by
  unfold near at f
  push_neg at f
  obtain ⟨k,l⟩ := f
  have a := pow_le_pow_left₀ (half_pos g).le l 2
  rw [sq_abs] at a
  exact a.trans (single_le_sum (f:=fun k => (x k-y k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ k))

end ClockNetwork.ProgramPacking
