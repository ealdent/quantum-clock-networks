import Formal.ClockSiteSimple

/-!
A necessary condition for any tilt to work. The quadratic terms
give a threshold. Everything beyond that quadratic form is a sum
of losses. This concerns the specified family of local tests.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

def K (n : ℕ) : ℝ := n-2
def R (n : ℕ) : ℝ := (K n+5)/3
def discriminant (n : ℕ) (b : ℝ) := (K n*b-2)*(b+R n)+K n*b^2

def quadratic (n : ℕ) (b d s y z : ℝ) :=
  (K n*b-2)*s^2 - 2*K n*b*d*s - K n*(b+R n)*d^2 -
    (2*z^2 + K n*(y-z)^2 + K n*(K n-1)/3*y^2)

variable {n : ℕ} {b : ℝ}

theorem decomposition (n : ℕ) (v : Directions) (b : ℝ) :
    gain n v b = quadratic n b (v false).s (v true).s (1-(v false).c) (1-(v true).c) := by
  have k : (v false).s^2 = 1-(v false).c^2 := by linarith [(v false).unit]
  have d : (v true).s^2 = 1-(v true).c^2 := by linarith [(v true).unit]
  unfold gain paired quadratic R K
  rw [k,d]
  ring

theorem square (n : ℕ) (b d s y z : ℝ) :
    (b+R n)*quadratic n b d s y z =
    discriminant n b*s^2 - K n*((b+R n)*d+b*s)^2 -
      (b+R n)*(2*z^2 + K n*(y-z)^2 + K n*(K n-1)/3*y^2) := by
  unfold quadratic discriminant
  ring

theorem span (a : 2 < n) : 1 ≤ K n := by
  have t : 3 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt a
  unfold K
  linarith

theorem divisor (a : 2 < n) (h : 0 ≤ b) : 0 < b+R n := by
  unfold R
  linarith [span a]

theorem ceiling (a : 2 < n) (h : 0 ≤ b) (v : Directions) :
    (b+R n)*gain n v b ≤ discriminant n b*(v true).s^2 := by
  rw [decomposition,square]
  have d : 0 < K n := lt_of_lt_of_le zero_lt_one (span a)
  have k : 0 ≤ K n-1 := sub_nonneg.mpr (span a)
  have r := divisor a h
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

theorem above (a : 2 < n) (v : Directions) (b : ℝ) :
    2 < predicted n v b ↔ 0 < gain n v b := by
  rw [predicted,lt_add_iff_pos_right,mul_pos_iff_of_pos_left (positive a)]

theorem necessary (a : 2 < n) (h : 0 ≤ b) (v : Directions)
    (k : 2 < predicted n v b) : 0 < discriminant n b := by
  have p := (mul_pos (divisor a h) ((above a v b).mp k)).trans_le (ceiling a h v)
  by_contra! m
  exact p.not_ge (mul_nonpos_of_nonpos_of_nonneg m (sq_nonneg _))

end ClockNetwork.EdgeBell
