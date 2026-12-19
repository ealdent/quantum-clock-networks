import Formal.ClockSiteSmall

/-!
A uniform upper bound for all axes, including choices that depend
on size. Reading the sign on the first setting attains the same
leading coefficient for every visibility.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EdgeBell
open Token Circle OrderBell

variable {n : ℕ} {b : ℝ}

def leading (b : ℝ) := b^2/(1+b)

theorem unit_abs (v : Fresh.Axes) : |v.c| ≤ 1 ∧ |v.s| ≤ 1 := by
  have a := v.unit
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg v.c,sq_nonneg v.s]

theorem first_loss (a : 2 < n) (h : 0 ≤ b) (v : Fresh.Axes) :
    gain n (straight v) b ≤ K n*leading b := by
  have t : 0 < 1+b := by positivity
  have k := span a
  have d : K n*leading b - gain n (straight v) b =
      K n/(1+b)*((1+b)*(1-v.c)-b)^2+4*(1-v.c) := by
    rw [straight_gain,K,leading]; field_simp; ring
  have r : 0 ≤ 1-v.c := sub_nonneg.mpr (abs_le.mp (unit_abs v).1).2
  have u : 0 ≤ K n := by linarith
  rw [← sub_nonneg,d]
  positivity

def target (b : ℝ) (h : 0 ≤ b) := straight (tilt (1/(1+b)) (by
  have a : 1/(1+b) ≤ 1 := (div_le_one (by positivity : 0 < 1+b)).mpr (by linarith)
  exact pow_le_one₀ (by positivity) a))

theorem attained (n : ℕ) (b : ℝ) (h : 0 ≤ b) :
    gain n (target b h) b = K n*leading b - 4*(b/(1+b)) := by
  rw [target,straight_gain]
  simp only [tilt,K,leading]
  have k : 0 < 1+b := by linarith
  field_simp
  ring

theorem second_loss (v : Directions) (h : 0 ≤ b) (l : b ≤ 1) :
    paired v b - paired (straight (v true)) b ≤ 2*(1-(v false).c) + 2*|(v false).s| := by
  have c := abs_le.mp (unit_abs (v true)).1
  have d := abs_le.mp (unit_abs (v false)).1
  have g := mul_nonneg (by linarith : 0 ≤ 1+(v true).c) (by linarith : 0 ≤ 1-(v false).c)
  have u : -(b*(v false).s*(v true).s) ≤ |(v false).s| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h]
    exact (mul_le_of_le_one_right (by positivity) (unit_abs (v true)).2).trans
      (mul_le_of_le_one_left (abs_nonneg _) l)
  simp only [paired,straight,if_true,Bool.false_eq_true,if_false]
  nlinarith [(v false).unit,sq_nonneg (v false).s,mul_nonneg h (sq_nonneg (v false).s)]

theorem allowance {k d a : ℝ} (w : 8 ≤ k) (e : a^2 + d^2 = 1) :
    k*(2*(1-a)+2*|d|) - 2/3*k*(k-1)*(1-a) ≤ 6 := by
  have c : d^2 ≤ 2*(1-a) := by nlinarith [sq_nonneg (1-a)]
  have p : 0 ≤ 1-a := by nlinarith
  have h : k*(k-4) ≥ k^2/2 := by nlinarith
  have r := mul_le_mul_of_nonneg_right h p
  have l := mul_le_mul_of_nonneg_left c (sq_nonneg k)
  have t := sq_nonneg (k*|d|-6)
  rw [sub_sq,mul_pow,sq_abs] at t
  linarith

theorem uniform (m : 10 ≤ n) (h : 0 ≤ b) (l : b ≤ 1) (v : Directions) :
    gain n v b ≤ K n*leading b+6 := by
  have a : 8 ≤ K n := by
    have k : 10 ≤ (n:ℝ) := by exact_mod_cast m
    unfold K; linarith
  have p := mul_le_mul_of_nonneg_left (second_loss v h l) (show 0 ≤ K n by linarith)
  have d := allowance a (v false).unit
  have y : gain n v b - gain n (straight (v true)) b =
      K n*(paired v b-paired (straight (v true)) b) - 2/3*K n*(K n-1)*(1-(v false).c) := by
    simp only [gain,K,straight,if_true,if_false,Bool.false_eq_true]
    ring
  linarith [first_loss (by omega : 2 < n) h (v true)]

end ClockNetwork.EdgeBell
