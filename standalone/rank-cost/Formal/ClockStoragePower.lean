import Formal.ClockStorageSupport

/-!
With k independent links, the dimension times the kth power
of the root error has a strictly positive lower bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

variable {H P : Operator X} (L : Z → Link H P)
def scale := 2*(1 + bill L)
def price := (1:ℝ)/2 / (scale L)^Fintype.card Z
theorem positive : 0 < price L := by
  have := bill_nn L
  unfold price scale
  positivity

variable (s : SymmetricOp H) (b : Sharp P) (g : independent L)
variable {r : Reference Y} {ε : ℝ}
include s b g

theorem support (B : Reservoir.Basis r.law I) (l : 0 < ε) (z : reads H P r ε) :
    price L ≤ ((law r B).footprint.card:ℝ) * (Real.sqrt ε)^Fintype.card Z := by
  have a := bill_nn L
  have d : 0 < scale L := by unfold scale; positivity
  have h : 0 < scale L * Real.sqrt ε := by positivity
  let t := 1/(scale L*Real.sqrt ε)
  let n := ⌊t⌋₊
  have m : (n:ℝ) * (scale L * Real.sqrt ε) ≤ 1 :=
    (le_div_iff₀ h).mp (Nat.floor_le (by unfold t;positivity))
  have c : 1/2 ≤ 1 - (n:ℝ) * (bill L * Real.sqrt ε) := by
    unfold scale at m
    linarith only [m,show 0 ≤ (n:ℝ)*Real.sqrt ε by positivity]
  have p := pow_le_pow_left₀ (show 0 ≤ t by unfold t;positivity)
    (Nat.lt_floor_add_one t).le (Fintype.card Z)
  have f := (mul_le_mul p c (by norm_num) (by positivity)).trans (required L B s b g l.le z n)
  unfold t at f
  rw [div_pow,one_pow,mul_pow,one_div,inv_mul_eq_div,div_mul_eq_div_div,
    div_le_iff₀ (by positivity)] at f
  exact f

theorem dimension (l : 0 < ε) (z : reads H P r ε) :
    price L ≤ (Fintype.card Y:ℝ) * (Real.sqrt ε)^Fintype.card Z := by
  let B := Reservoir.energyBasis r.herm
  refine (support L s b g B l z).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast (law r B).small.trans_eq (Fintype.card_fin _)

theorem even (k : ℕ) (a : Fintype.card Z = 2*k) (l : 0 < ε) (z : reads H P r ε) :
    price L ≤ (Fintype.card Y:ℝ) * ε^k := by
  have m := dimension L s b g l z
  rw [a,pow_mul,Real.sq_sqrt l.le] at m
  exact m

end ClockNetwork.Storage
