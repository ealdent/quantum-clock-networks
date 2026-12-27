import Formal.ClockOddScoreOptimum

/-!
The first nonzero odd central moment controls the exact order and coefficient of the best three-port advantage. The statement is for every fixed pair of positive offsets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

def gain (C : Model U) (x : X → ℂ) (k : ℕ) :=
  |scale (OddLag.weight C x) (center (OddLag.weight C x) C.F) k| / Real.sqrt 3

def shape (m : ℕ) (u v : ℝ) := (u+v)^m - (u^m+v^m)

theorem positive (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k) :
    0 < gain C x k := div_pos (abs_pos.mpr (OddPower.live h)) (by positivity)

theorem limit (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k) (r : 0 < u) (s : 0 < v) :
    Tendsto (fun t : ℝ => (score C x u v t - 1/2) / t^(2*k+1)) (𝓝[>] 0)
      (𝓝 (gain C x k * shape (2*k+1) u v)) := by
  have b := (OddLag.range h (OddLag.centered C.F (OddLag.normalized C e))).1
  have w := (OddPower.triangle_limit e h u v).value.abs.div_const (Real.sqrt 3)
  rw [abs_mul,abs_of_neg (sub_neg.mpr (OddPower.strict b r s)),neg_sub,
    ← div_mul_eq_mul_div] at w
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t y
  have tpos : 0 < t := y
  rw [abs_div,abs_of_pos (pow_pos tpos _),score,points,add_sub_cancel_left,div_right_comm]

theorem cubic (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) 1) :
    Tendsto (fun t : ℝ => (score C x 1 1 t - 1/2) / t^3) (𝓝[>] 0)
      (𝓝 (|OddLag.moment (OddLag.weight C x) (center (OddLag.weight C x) C.F) 3| /
        Real.sqrt 3)) := by
  have w := limit e h zero_lt_one zero_lt_one
  convert w using 2
  norm_num [gain,shape,OddPower.scale,Nat.factorial,abs_div,abs_mul]
  ring

end ClockNetwork.OddScore
