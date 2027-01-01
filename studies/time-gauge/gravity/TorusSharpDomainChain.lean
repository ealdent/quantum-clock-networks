import TorusSharpDomainBase
import Mathlib.Analysis.PSeries

/-! # No square-summable nonreal eigenvector on a one-sided number chain -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open Filter

/-- A positive lower bound of harmonic order on a tail contradicts summability. -/
private theorem harmonic_bound {u : ℕ → ℝ} (hu : Summable u) {b : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, b ≤ ((n : ℝ) + 1) * u n) : b ≤ 0 := by
  by_contra! hb
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded_eventually (hu.div_const b) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) hb,one_mul,mul_comm (u n)]
  exact hn

private theorem current_bound (a v w : ℂ) (r B : ℝ) (ha : ‖a‖ ≤ B) :
    r * (a * w * conj v).im ≤ |r| * B * (‖v‖^2 + ‖w‖^2) := by
  have h : ‖w‖ * ‖v‖ ≤ ‖v‖^2 + ‖w‖^2 := by
    nlinarith [sq_nonneg (‖v‖ - ‖w‖),sq_nonneg ‖v‖,sq_nonneg ‖w‖]
  calc
    _ ≤ |r * (a * w * conj v).im| := le_abs_self _
    _ ≤ |r| * ‖a * w * conj v‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
    _ = |r| * ‖a‖ * (‖w‖ * ‖v‖) := by rw [norm_mul,norm_mul,Complex.norm_conj]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) h
      (by positivity) (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans ha))

private theorem current_step (z a b u v w : ℂ)
    (h : conj a * u + b * w = z * v) :
    (b * w * conj v).im = (a * v * conj u).im + z.im * ‖v‖^2 := by
  have he : conj (a * v * conj u) + b * w * conj v = z * (Complex.normSq v : ℂ) := by
    rw [map_mul,map_mul,starRingEnd_self_apply,← Complex.mul_conj]
    linear_combination conj v * h
  apply_fun Complex.im at he
  rw [Complex.add_im,Complex.conj_im,Complex.mul_im z,Complex.ofReal_im,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
  linarith

/-- With at most linear growth of the off-diagonal entries, a nonreal
eigenvalue forces all coefficients to vanish. No entry needs to be nonzero. -/
theorem jacobi_no_defect {z : ℂ} (hz : z.im ≠ 0) {a f : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ C * ((n : ℝ) + 1))
    (hf : Summable fun n => ‖f n‖^2)
    (h0 : a 0 * f 1 = z * f 0)
    (hs : ∀ n, conj (a n) * f n + a (n+1) * f (n+2) = z * f (n+1)) :
    ∀ n, f n = 0 := by
  let J (n : ℕ) := z.im * (a n * f (n+1) * conj (f n)).im
  have hJ (n : ℕ) : J (n+1) = J n + z.im^2 * ‖f (n+1)‖^2 := by
    unfold J
    rw [current_step _ _ _ _ _ _ (hs n)]
    ring
  have hm : Monotone J := monotone_nat_of_le_succ fun n => by
    rw [hJ]
    exact le_add_of_nonneg_right (by positivity)
  have hzero : J 0 = z.im^2 * ‖f 0‖^2 := by
    have h := current_step z 0 (a 0) 0 (f 0) (f 1) (by simpa using h0)
    simp only [zero_mul,Complex.zero_im,zero_add] at h
    unfold J
    rw [h]
    ring
  have hvan (k : ℕ) : J k = 0 := by
    refine le_antisymm ?_ ((show 0 ≤ J 0 by rw [hzero]; positivity).trans (hm (Nat.zero_le k)))
    have ht := (hf.add ((summable_nat_add_iff 1).mpr hf)).mul_left (|z.im| * C)
    apply harmonic_bound ht
    filter_upwards [eventually_ge_atTop k] with n hn
    refine (hm hn).trans ?_
    calc
      J n ≤ |z.im| * (C * ((n : ℝ) + 1)) * (‖f n‖^2 + ‖f (n+1)‖^2) :=
        current_bound _ _ _ _ _ (ha n)
      _ = _ := by ring
  intro n
  have he : z.im^2 * ‖f n‖^2 = 0 := by
    cases n with
    | zero => exact hzero.symm.trans (hvan 0)
    | succ n =>
      have h := hJ n
      rw [hvan,hvan,zero_add] at h
      exact h.symm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hz)))

#print axioms jacobi_no_defect

end ADM.Quantum.Sharp.Free
