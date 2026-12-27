import Formal.ClockPhaseCirclePolygon

/-!
A zero integrated deficit forces equality of the two rational tests at the positive scale one. Therefore the diagonal and the discarded nonnegative terms must all be tight.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


theorem equal_pole (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (s : score w a = score v b) :
    pole w a 3 = pole v b 3 := by
  have f : deficit w a v b =ᶠ[𝓝 (1:ℝ)] (fun _ => 0) := by
    filter_upwards [le_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
    obtain ⟨i,j⟩ := sandwich p g e c ht
    rw [s,sub_self] at j
    exact le_antisymm j i
  have h : HasDerivAt (deficit w a v b) (curve v b 1 - curve w a 1) 1 :=
    (slope v b 1).sub (slope w a 1)
  have r := (h.congr_of_eventuallyEq f.symm).unique (hasDerivAt_const (1:ℝ) (0:ℝ))
  rw [relation _ _ one_ne_zero,relation _ _ one_ne_zero,c,
    show (1:ℝ)+2*1^2=3 by norm_num] at r
  linarith only [r]

theorem tight (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (s : score w a = score v b) :
    ∑ i, w i = (m:ℝ)*atom w a ∧
    residual w a 3 m = atom w a * ((m:ℝ)^2 / (3-1)) := by
  have h : (1:ℝ) < 3 := by norm_num
  have k := congrArg (fun r => kernel 3 m*r) (equal_pole p g e c s)
  dsimp only at k
  rw [split_pole,split_pole] at k
  have x := polynomial h p c g.moments e.cancels
  have y := all (a:=b) h e.weights m
  rw [exact_mean e.cancels le_rfl,← c] at y
  have d := diagonal (a:=a) h g.weights m
  have j := mul_le_mul_of_nonneg_left g.diagonal (Nat.cast_nonneg m)
  refine ⟨g.diagonal.antisymm (le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr p)),?_⟩
  · linarith only [k,x,y,d]
  linarith only [k,x,y,j,d]

end ClockNetwork.PhaseCircle
