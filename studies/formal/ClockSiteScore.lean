import Formal.ClockSiteArrows

/-!
Closed form for an arbitrary fixed bond in every normalized ground
wave. The visibility b interpolates between coherent preparation and
a discarded copy of the arrows. Both settings may be tilted.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

def singletonRate (n : ℕ) := ((n:ℝ)-1)/volume n

def gain (n : ℕ) (v : Directions) (b : ℝ) :=
  4*((v true).c-1) + ((n:ℝ)-2)*(paired v b-2) +
    2/3*((n:ℝ)-2)*(n-3)*((v false).c-1)

def predicted (n : ℕ) (v : Directions) (b : ℝ) := 2 + singletonRate n * gain n v b

variable (v : Directions) (b : ℝ)
omit [NeZero n] [Fact (2 < n)] in
theorem triple (n : ℕ) : 6*(n.choose 3:ℝ) = n*((n:ℝ)-1)*(n-2) := by
  cases n with
  | zero => norm_num
  | succ m =>
    have h := choose_three m
    push_cast
    linarith

omit [NeZero n] [Fact (2 < n)] in
theorem algebra (n : ℕ) :
    4*((v true).c-1)*(Circle.multiplicity n-1) + 4*((v false).c-1)*n.choose 3 +
    2*extra v b*(Circle.multiplicity n-n) = ((n:ℝ)-1)*gain n v b := by
  have c : (n.choose 3:ℝ) = n*((n:ℝ)-1)*(n-2)/6 := by linarith [triple n]
  have a : (n.choose 2:ℝ) = n*((n:ℝ)-1)/2 := by linarith [choose_two n]
  rw [gain,extra,Circle.multiplicity,c,a]
  ring

variable (i : ZMod n)
theorem row_sum :
    picturesSum (row i v b) = 2 * volume n + ((n:ℝ)-1)*gain n v b := by
  have a (t : ZMod n) (j : Option (Gap n)) :=
    per_row v b i _ (Circle.choose t j).property
  unfold picturesSum
  simp only [a,sum_add_distrib,← mul_sum]
  have c : (∑ _t : ZMod n, ∑ _j : Option (Gap n), (2:ℝ)) = 2 * volume n := by
    rw [← number]
    simp only [picturesSum,mul_sum,mul_one]
  have p := roots i
  have r := roots (i+1)
  have d := right_arrows i
  have h := left_arrows i
  have k := contacts i false
  have l := contacts (i+1) true
  unfold picturesSum at p r d h k l
  rw [c,p,r,d,h,k,l,← algebra]
  ring

variable [NeZero q] (u : Wave n q) (e : (n : ZMod q) ≠ 0)
variable (g : Wall.energy (fixed (graph n)) u = 0) (w : weight u = 1)
include e g w

theorem exact_noise : noisy i v u b = predicted n v b := by
  obtain ⟨h,p⟩ := (Wall.zero _ e u).mp g
  rw [reduced i v u e g b,marginal_law u e p h w (row i v b),row_sum,predicted,singletonRate]
  have c := volume_pos (Nat.pos_of_ne_zero (NeZero.ne n))
  field_simp

theorem exact_score : Bell.score (protocol i v) u = predicted n v 1 := by
  simpa [noisy] using exact_noise v 1 i u e g w

end ClockNetwork.EdgeBell
