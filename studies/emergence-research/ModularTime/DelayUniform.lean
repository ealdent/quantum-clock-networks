import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace ModularTime.RandomDelay
open Real Set MeasureTheory Filter

structure Displacement (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ t, 0 ≤ f t
  zero : f 0 = 0
  even : ∀ t, f (-t) = f t
  add : ∀ s t, f (s+t) ≤ f s + f t

variable {f : ℝ → ℝ} {a t : ℝ}

theorem Displacement.local_bound (h : Displacement f) (ht : 0 ≤ t) (ha : t ≤ a) :
    a*(f t)^2 ≤ 4 * ∫ u in -a..a, (f u)^2 := by
  have ac := ht.trans ha
  let F := fun u => (f u)^2
  have c : Continuous F := h.cont.pow 2
  have d : Continuous (fun x => F (t-x)) := c.comp (continuous_const.sub continuous_id)
  have m : ∀ u v : ℝ, -a ≤ u → u ≤ v → v ≤ a →
      (∫ x in u..v, F x) ≤ ∫ x in -a..a, F x :=
    fun _ _ l r s => intervalIntegral.integral_mono_interval l r s
      (Eventually.of_forall (fun x => sq_nonneg (f x))) (c.intervalIntegrable _ _)
  have k : (∫ _ : ℝ in 0..a, (f t)^2) ≤ ∫ u in 0..a, 2*(F u + F (t-u)) := by
    refine intervalIntegral.integral_mono_on ac (intervalIntegrable_const)
      ((continuous_const.mul (c.add d)).intervalIntegrable _ _) ?_
    intro u _
    have w := h.add u (t-u)
    rw [add_sub_cancel] at w
    change (f t)^2 ≤ 2 * ((f u)^2 + (f (t-u))^2)
    nlinarith [h.pos t, sq_nonneg (f u - f (t-u))]
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (c.intervalIntegrable _ _) (d.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left F,sub_zero] at k
  change a*(f t)^2 ≤ 4 * ∫ x in -a..a, F x
  linarith [m 0 a (neg_nonpos.mpr ac) ac le_rfl, m (t-a) t (by linarith) (by linarith) ha]

theorem Displacement.repeat_bound (h : Displacement f) (n : ℕ) (x : ℝ) :
    f (n*x) ≤ n*f x := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    exact (h.add _ _).trans (add_le_add_right ih _)

/-- One interval controls every later displacement, independent of dimension. -/
theorem Displacement.uniform (h : Displacement f) (ha : 0 < a) (t : ℝ) :
    a*(f t)^2 ≤ 4 * (1+|t|/a)^2 * ∫ u in -a..a, (f u)^2 := by
  let n := ⌊|t|/a⌋₊+1
  have n0 : 0 < (n : ℝ) := by simp [n]; positivity
  have nhi : (n:ℝ) ≤ 1+|t|/a := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (div_nonneg (abs_nonneg t) ha.le)]
  have nlo : |t|/a ≤ (n:ℝ) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (|t|/a)).le
  have u := h.local_bound (div_nonneg (abs_nonneg t) n0.le)
    ((div_le_iff₀ n0).mpr (by rw [mul_comm]; exact (div_le_iff₀ ha).mp nlo))
  have y := h.repeat_bound n (|t|/n)
  have even : f |t| = f t := by
    rcases le_total 0 t with r|r
    · rw [abs_of_nonneg r]
    · rw [abs_of_nonpos r,h.even]
  rw [mul_div_cancel₀ _ n0.ne',even] at y
  have z : f t ≤ (1+|t|/a)*f (|t|/n) := y.trans (mul_le_mul_of_nonneg_right nhi (h.pos _))
  calc
    _ ≤ a*((1+|t|/a)*f (|t|/n))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.pos t) z _) ha.le
    _ = (1+|t|/a)^2*(a*(f (|t|/n))^2) := by ring
    _ ≤ _ := by
      have v := mul_le_mul_of_nonneg_left u (sq_nonneg (1+|t|/a))
      convert v using 1
      ring

end ModularTime.RandomDelay

