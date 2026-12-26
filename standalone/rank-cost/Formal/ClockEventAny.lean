import Formal.ClockEventSlices

/-!
Every binary question about the dials costs at most
the coupling magnitude, including any union of answers.
A question on one dial pays only the one-line cost.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (f : Choice d → ℝ) (v : Choice d → ℂ)
def lines (b : ℝ) :=
  ∀ i x u, weight (line (fun j => f (arrange i j x)) u) ≤ b*weight u

theorem every_line {b : ℝ} (g : lines f b) (i : Bool) :
    weight (onLine f i v) ≤ b*weight v := by
  have s (x : ZMod d) :
      weight (line (fun j => f (arrange i j x)) (fun j => v (arrange i j x))) ≤
      b * weight (fun j => v (arrange i j x)) := g i x _
  rw [weight,weight,Fintype.sum_prod_type,Fintype.sum_prod_type]
  cases i
  · rw [mul_sum]
    exact sum_le_sum fun x _ => s x
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x y => Complex.normSq (v (x,y))),mul_sum]
  exact sum_le_sum fun x _ => s x

theorem every_slice {b : ℝ} (g : lines f b) (l : Flags) :
    weight (slice f l v) ≤ 4*b * weight v := by
  have j : weight (slice f l v) ≤ 2*(weight (onLine f true v)+weight (onLine f false v)) := by
    rw [weight,weight,weight,← sum_add_distrib,mul_sum]
    exact sum_le_sum fun _ _ =>
      Tolerance.pair_bound _ _ (enabled_small _ _) (enabled_small _ _)
  linarith only [j,every_line f v g true,every_line f v g false]

variable (L : Model d X Y)
theorem any_test (g : ∀ q, f q ∈ Set.Icc (0:ℝ) 1) :
    usable L (dialTest f X Y) |L.a| := by
  refine ⟨test_effect _ g,test_sharp _ _,?_⟩
  have h : lines f (1/4) := fun _ _ _ => (line_bound _ (1/2) _).trans
    (mul_le_mul_of_nonneg_right (half _ (fun _ => g _)) (weight_nn _))
  have z := lift_bound L f _ (fun l w => every_slice f w h l)
  norm_num only [sq_abs,show (4:ℝ)*(1/4)=1 by norm_num,mul_one] at z ⊢
  exact z

variable (a : ZMod d → ℝ) (c : ℝ)
theorem only_first (l : Flags) :
    weight (slice (fun q => a q.1) l v) ≤ square a c * weight v := by
  have z (q : Choice d) : onLine (fun q => a q.1) false v q = 0 := by
    simp [onLine,line,Tolerance.move,dialAt,arrange]
  simp only [weight,slice,z,mul_zero,add_zero,Fintype.sum_prod_type]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x y => Complex.normSq (v (x,y))),mul_sum]
  refine sum_le_sum fun y _ => ?_
  exact le_trans (sum_le_sum fun _ _ => drop _ (enabled_small true l))
    (line_bound a c (fun i => v (i,y)))

theorem single (g : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) {ε : ℝ}
    (z : L.a^2*square a c ≤ ε^2) : usable L (dialTest (fun q => a q.1) X Y) ε := by
  refine ⟨test_effect _ (fun _ => g _),test_sharp _ _,fun u => ?_⟩
  exact (lift_bound L _ _ (fun l w => only_first w a c l) u).trans
    (mul_le_mul_of_nonneg_right z (weight_nn _))

end ClockNetwork.Event
