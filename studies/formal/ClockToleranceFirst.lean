import Formal.ClockToleranceRadius

/-!
In the low residual range a positive far probability
is allowed. The radial rule attains the supporting line,
including the zero budget endpoint.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

def highest (n q v : ℝ) :=
  IsGreatest {z | ∃ f : Scheme n, f.cost ≤ q ∧ f.hit=z} v
def low (n q : ℝ) := (1+n*scale n q*size n)/width n

variable {n q : ℝ} (h : 0 < n) (u : 0 ≤ q) (k : q ≤ kink n)
include h u k
theorem radial : highest n q (low n q) := by
  have m : 0 ≤ scale n q := Real.sqrt_nonneg _
  let v := build h (mul_nonneg m (by positivity : 0 ≤ n+2)) (mul_nonneg m h.le)
    (cap_radius h k)
  have c : v.cost = q := (build_cost ..).trans (cost_radius h u)
  have a : v.hit = low n q := by
    rw [low,eq_div_iff (width_pos h).ne',mul_comm,v.objective]
    unfold v
    rw [build_x,build_y]
    unfold size disk direction
    ring
  refine ⟨⟨v,c.le,a⟩,?_⟩
  rintro _ ⟨w,b,rfl⟩
  rw [← a]
  apply directed h
  unfold v
  rw [build_x,build_y]
  have g := b.trans (cost_radius h u).ge
  rcases u.eq_or_lt with z | p
  · rw [← z] at b ⊢
    have b' : w.x^2+w.y^2 ≤ 0 := b
    have x : w.x=0 := by nlinarith [sq_nonneg w.y]
    have y : w.y=0 := by nlinarith [sq_nonneg w.x]
    simp [scale,x,y,direction]
  have j : 0 < scale n q := Real.sqrt_pos.mpr (div_pos p (size_pos h))
  refine support h w g ?_ ?_ (Or.inl (by ring))
  · rw [show (2*n+1)*(scale n q*(n+2))-scale n q*n =
      scale n q*(2*n^2+4*n+2) by ring]
    positivity
  exact le_of_eq (by ring)

end ClockNetwork.Tolerance
