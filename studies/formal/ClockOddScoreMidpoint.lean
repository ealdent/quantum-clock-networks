import Formal.ClockOddScoreLimit

/-!
For a fixed time span equal gaps uniquely maximize the leading coefficient. Against each fixed unequal split this yields a strict operational comparison at sufficiently small scale.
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

theorem strict (b : 2 ≤ m) (r : 0 ≤ u) (s : 0 ≤ v) (w : u ≠ v) :
    shape m u v < shape m ((u+v)/2) ((u+v)/2) := by
  have p := (strictConvexOn_pow b).2 (show u ∈ Set.Ici (0:ℝ) from r)
    (show v ∈ Set.Ici (0:ℝ) from s) w
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*u+1/2*v = (u+v)/2 by ring] at p
  rw [shape,shape,add_halves]
  linarith

theorem unequal (e : dot x x = 1) (a : ¬ OddLag.Balanced C x) (r : 0 < u) (s : 0 < v)
    (w : u ≠ v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), score C x u v t < score C x ((u+v)/2) ((u+v)/2) t := by
  obtain ⟨k,h⟩ := OddLag.first.mp a
  have b := (OddLag.range h (OddLag.centered C.F (OddLag.normalized C e))).1
  have y : 0 < (u+v)/2 := by positivity
  have j := mul_lt_mul_of_pos_left (strict (m:=2*k+1) (by omega) r.le s.le w) (positive h)
  have g := (limit e h r s).eventually_lt (limit e h y y) j
  filter_upwards [g,self_mem_nhdsWithin] with t q p
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right
    (pow_pos (show 0 < t from p) (2*k+1))).mp q)

end ClockNetwork.OddScore
