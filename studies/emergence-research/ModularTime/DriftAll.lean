import ModularTime.DriftStep

noncomputable section
namespace ModularTime.Drift
variable {A : Type*} [NormedRing A] [NormedSpace ℝ A]
variable {C T : ℝ → A} {h q e : ℝ}
namespace Step
variable (B : Step C T h q e)
include B

theorem multiples {s : ℝ} (a : 0 ≤ s) (b : s ≤ h) (n : ℕ) (p : 0 < n) :
    ‖C (n*s)-T (n*s)‖ ≤ (n:ℝ)^2*(8*q+2*e) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases x : n = 0
    · simpa only [x,Nat.zero_add, Nat.cast_one,one_mul,one_pow] using B.interval a b
    have y : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr x
    have k : n*s/h ≤ (n:ℝ) :=
      (div_le_iff₀ B.time).mpr (mul_le_mul_of_nonneg_left b (by positivity))
    have j : 1 + (n:ℝ)*s/h ≤ (2*n + 1)*8 := by linarith
    have l : (1+(n:ℝ)*s/h)*q ≤ (2*n+1)*(8*q) :=
      (mul_le_mul_of_nonneg_right j B.defect).trans (by rw [mul_assoc])
    have z := B.add (show 0 ≤ (n:ℝ)*s by positivity) a b
    rw [Nat.cast_succ,add_mul,one_mul]
    have r := mul_le_mul_of_nonneg_right k B.defect
    have m := mul_le_mul_of_nonneg_right y B.defect
    have o := mul_le_mul_of_nonneg_right y B.precision
    nlinarith [ih (by omega), B.interval a b, B.defect, B.precision]

theorem positive {t : ℝ} (u : 0 ≤ t) :
    ‖C t-T t‖ ≤ (1+t/h)^2*(8*q+2*e) := by
  let n := ⌊t/h⌋₊+1
  have nn : 0 < n := Nat.succ_pos _
  have pn : 0 < (n:ℝ) := by exact_mod_cast nn
  have lo : t/h ≤ (n:ℝ) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (t/h)).le
  have hi : (n:ℝ) ≤ 1+t/h := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg u B.time.le)]
  have w := B.multiples (div_nonneg u pn.le)
    ((div_le_iff₀ pn).mpr (by rw [mul_comm]; exact (div_le_iff₀ B.time).mp lo)) n nn
  rw [mul_div_cancel₀ _ pn.ne'] at w
  exact w.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pn.le hi _) (by
    linarith [B.defect,B.precision]))

theorem all (symm : ∀ t, ‖C (-t)-T (-t)‖ = ‖C t-T t‖) (t : ℝ) :
    ‖C t-T t‖ ≤ (1+|t|/h)^2*(8*q+2*e) := by
  have w := B.positive (abs_nonneg t)
  have x : ‖C |t|-T |t|‖ = ‖C t-T t‖ := by
    rcases le_total 0 t with p|p
    · rw [abs_of_nonneg p]
    · rw [abs_of_nonpos p,symm]
  rwa [x] at w

end Step

end ModularTime.Drift
