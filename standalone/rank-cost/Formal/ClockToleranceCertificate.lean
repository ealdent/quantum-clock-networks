import Formal.ClockToleranceScheme

/-!
For fixed cost, a linear bound from the disk and
the nonnegative far probability certifies the optimizer.
The competitor may have negative differences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {n x y : ℝ}

def build (h : 0 < n) (a : 0 ≤ x) (b : 0 ≤ y) (c : cap n x y ≤ 1) : Scheme n :=
  let f := (1-cap n x y)/width n
  have g : 0 ≤ f := div_nonneg (sub_nonneg.mpr c) (width_pos h).le
  ⟨x+(y+f),y+f,f,by positivity,by positivity,g,by
    have e : width n * f = 1-cap n x y := mul_div_cancel₀ _ (width_pos h).ne'
    unfold width cap at e
    linear_combination e⟩

variable (h : 0 < n) (a : 0 ≤ x) (b : 0 ≤ y) (c : cap n x y ≤ 1)
theorem build_x : (build h a b c).x = x := add_sub_cancel_right ..
theorem build_y : (build h a b c).y = y := add_sub_cancel_right ..
theorem build_cost : (build h a b c).cost = disk x y := by rw [Scheme.cost,build_x,build_y]

include h in
theorem support (u : Scheme n) (k : disk u.x u.y ≤ disk x y)
    (j : 0 < (2*n+1)*x-y) (l : 0 ≤ n*x-(n+2)*y)
    (m : n*x-(n+2)*y = 0 ∨ cap n x y=1) :
    direction n u.x u.y ≤ direction n x y := by
  have f : x*(u.x-x)+y*(u.y-y) ≤ 0 := by
    unfold disk at k
    nlinarith only [k,sq_nonneg (u.x-x),sq_nonneg (u.y-y)]
  have v : (n*x-(n+2)*y)*(cap n u.x u.y-cap n x y) ≤ 0 := by
    rcases m with w | w
    · rw [w,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos l (sub_nonpos.mpr (u.feasible.trans w.ge))
  have p : 0 ≤ (2*n+1)*(n+2)-n := by nlinarith
  apply le_of_mul_le_mul_left _ j
  unfold cap at v
  unfold direction
  have g := mul_nonpos_of_nonneg_of_nonpos p f
  linear_combination v + g

end ClockNetwork.Tolerance
