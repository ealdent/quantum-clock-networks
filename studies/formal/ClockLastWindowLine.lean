import Formal.ClockLastWindowResiduals

/-!
Subtract a multiple of the left residual to kill the remaining coordinate. The dimension budget forces the difference to vanish. This works for noncyclic initial states too.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem zero_vector (e : dot x x = 0) : x = 0 := by
  rw [dot_self,Complex.ofReal_eq_zero,weight_zero] at e
  exact e

theorem no_room (u : Orbit f) (h : Fintype.card X ≤ t+1) (p : 0 < t) (a : ℝ) (z : ℂ)
    (w : ∀ i ≤ t, dot (f i) (right f t a - z • left f t a) = 0) :
    right f t a = z • left f t a := by
  let y := right f t a - z • left f t a
  have b (i : ℕ) (e : i ≤ t) : dot y (f i) = 0 := by
    rw [← dual,show dot (f i) y = 0 from w _ e,map_zero]
  have c := past u h (x:=y) (le_refl (t+1)) (fun i e _ => b i (by omega))
  apply sub_eq_zero.mp
  change y = 0
  apply zero_vector
  change dot y (right f t a - z • left f t a) = 0
  have l : dot y (f 1) = 0 := b _ p
  rw [dot_sub_r,dot_scale_r,right,left,dot_sub_r,dot_sub_r,dot_scale_r,dot_scale_r,
    b 0 (by omega),b t le_rfl,c,l]
  ring

theorem collinear (u : Orbit f) (g : Gap f t) (e : lag f t = (a:ℂ)) (p : 0 < t)
    (h : Fintype.card X ≤ t+1) (w : 1 - (a:ℂ)^2 ≠ 0) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ right f t a = z • left f t a := by
  let z := dot (f 0) (right f t a) / (1 - (a:ℂ)^2)
  have v : right f t a = z • left f t a := by
    apply no_room u h p
    intro i q
    rw [dot_sub_r,dot_scale_r]
    rcases Nat.eq_zero_or_pos i with rfl|i₀
    · rw [(left_size u g e p).2,show z * (1 - (a:ℂ)^2) = _ from div_mul_cancel₀ _ w,sub_self]
    rw [left_zero u g e i₀ q,right_zero u g e i₀ q,mul_zero,sub_zero]
  refine ⟨z,?_,v⟩
  have k := right_size u g e p
  rw [v,dot_scale_l,dot_scale_r,(left_size u g e p).1,← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self] at k
  exact Complex.ofReal_injective (show (Complex.normSq z:ℂ) = (1:ℝ) by
    rw [Complex.ofReal_one]
    exact mul_right_cancel₀ w (k.trans (one_mul _).symm))

end ClockNetwork.LastWindow
