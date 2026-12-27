import Formal.ClockPairSpanBound

/-!
Convert energy ordering and weak Sidon pairs to decidable tests on integer level labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EightGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open FiniteLadder (OnGrid)
open GridRadius (code)


def label (D : ℕ) (v : Fin d → ℤ) (i : Fin d) : ℤ := D*i.val + v i

def Valid (w : Fin d → ℤ) :=
  (∀ i j, i < j → w i < w j) ∧
  ∀ i j k l, i < j → k < l → w i+w j = w k+w l → i = k

theorem scale (p : 0 < D) (i : Fin d) : D*code D v i = ((label D v i : ℤ):ℝ) := by
  rw [code,mul_add,mul_div_cancel₀ _ (by positivity)]
  simp [label]

theorem sum (p : 0 < D) (i j k l : Fin d) :
    code D v i + code D v j = code D v k + code D v l ↔
    label D v i + label D v j = label D v k + label D v l := by
  rw [← mul_right_inj' (by positivity : (D:ℝ) ≠ 0),mul_add,mul_add,scale p,scale p,scale p,scale p]
  norm_cast

theorem valid (p : 0 < D) (h : StrictMono (code D v)) (z : Weak (code D v)) :
    Valid (label D v) := by
  constructor
  · intro i j g
    have b := mul_lt_mul_of_pos_left (h g) (by positivity : (0:ℝ) < D)
    rw [scale p,scale p] at b
    exact_mod_cast b
  intro i j k l a b e
  exact PairGrid.first a b (z i j k l a.ne b.ne ((sum p i j k l).mpr e))

theorem order (p : 0 < D) (a : Valid (label D v)) : StrictMono (code D v) := by
  intro i j b
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) D)
  rw [scale p,scale p]
  exact_mod_cast a.1 _ _ b

end ClockNetwork.EightGrid
