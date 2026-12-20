import Formal.ClockOddBendConcavity

/-!
A symmetric strictly concave function with zero endpoints is strictly positive inside the interval and uniquely maximized at its midpoint. Apply this to the signed triangle.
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

theorem symmetric (p f : X → ℝ) (c s u : ℝ) :
    graph p f c s (s-u) = graph p f c s u := by
  rw [graph,graph,split,split,sub_sub_cancel,mul_comm (OddLag.wave p f (s-u))]

theorem boundary (f : X → ℝ) (w : ∑ i, p i = 1) (c s : ℝ) :
    graph p f c s 0 = 0 ∧ graph p f c s s = 0 := by
  simp only [graph,split,sub_zero,sub_self,OddLag.zero w,one_mul,mul_one,Complex.mul_conj,
    Complex.ofReal_im,mul_zero,and_self]

theorem interior (w : ∑ i, p i = 1) (h : StrictConcaveOn ℝ (Set.Icc (0:ℝ) s) (graph p f c s))
    (a : 0 < u) (b : u < s) : 0 < graph p f c s u := by
  have r := a.trans b
  have l := h.2 (Set.left_mem_Icc.mpr r.le) (Set.right_mem_Icc.mpr r.le) r.ne
    (show 0 < 1-u/s from sub_pos.mpr ((div_lt_one r).mpr b)) (div_pos a r)
    (by ring)
  simpa only [smul_eq_mul,(boundary f w c s).1,(boundary f w c s).2,mul_zero,zero_add,
    div_mul_cancel₀ _ r.ne'] using l

theorem best (h : StrictConcaveOn ℝ (Set.Icc (0:ℝ) s) (graph p f c s))
    (a : u ∈ Set.Icc (0:ℝ) s) (b : u ≠ s/2) : graph p f c s u < graph p f c s (s/2) := by
  have q : s-u ∈ Set.Icc (0:ℝ) s := ⟨sub_nonneg.mpr a.2,sub_le_self _ a.1⟩
  have l := h.2 a q (fun z => b (by linarith)) (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,symmetric,show (1:ℝ)/2*u+1/2*(s-u) = s/2 by ring] at l
  linarith

theorem peak (w : ∑ i, p i = 1) (h : StrictConcaveOn ℝ (Set.Icc (0:ℝ) s) (graph p f c s))
    (a : 0 < u) (b : u < s) (q : u ≠ s/2) :
    |(split p f s u).im| < |(split p f s (s/2)).im| := by
  have j := best h ⟨a.le,b.le⟩ q
  have l := interior w h a b
  have z : |graph p f c s u| < |graph p f c s (s/2)| := by
    rwa [abs_of_pos l,abs_of_pos (l.trans j)]
  rw [graph,graph,abs_mul,abs_mul] at z
  exact lt_of_mul_lt_mul_left z (abs_nonneg _)

end ClockNetwork.OddBend
