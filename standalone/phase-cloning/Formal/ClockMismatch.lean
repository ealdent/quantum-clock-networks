import Formal.ClockBlankField
import Formal.ClockGap

/-!
An uncentred variant of the arm estimate. Its reference amplitude
can depend on the entire setting string. A separate estimate on the
blank words controls those reference amplitudes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {B : Type} [Fintype B] (f : Policy (graph n) B) (u : State (graph n) B → ℂ)

theorem to_lift (c : ZMod n → ℂ) :
    weight (fun a => u a - lift f c a) ≤ errors f u +
      ∑ a : Good f, Complex.normSq (u a.val - c a.val.1) := by
  rw [← sum_good f (fun a => Complex.normSq (u a - c a.1)),weight,errors,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  by_cases v : Valid f a.1 a.2
  · rw [if_pos v,lift,if_pos v,(penalty_zero ..).mpr v,zero_mul,zero_add]
  rw [if_neg v,lift,if_neg v,sub_zero,add_zero]
  exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (penalty_one f a v)

theorem to_flat (c : ℂ) :
    weight (fun a => u a - flat f c a) ≤ errors f u +
      ∑ a : Good f, Complex.normSq (u a.val - c) := to_lift f u (fun _ => c)

def branchFactor (n : ℕ) (s : ℝ) := multiplicity n * ((n:ℝ)+s)

omit [Fintype B] [NeZero n] [Fact (2 < n)] in
theorem branch_ge (n : ℕ) {s : ℝ} (q : 1 ≤ s) : 1 ≤ branchFactor n s :=
  one_le_mul_of_one_le_of_one_le (multiplicity_ge _) (q.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem to_origins (c : ZMod n → ℂ) {s : ℝ} (qs : 1 ≤ s) :
    weight (fun a => u a - lift f c a) ≤
    branchFactor n s * (errors f u + (∑ i, within f u i) +
      weight (fun i => top u i - c i) / s) := by
  have p : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have q := zero_lt_one.trans_le qs
  have est (a : Good f) :
      Complex.normSq (u a.val - c a.val.1) ≤ ((n:ℝ)+s) *
        (within f u a.val.1 + Complex.normSq (top u a.val.1 - c a.val.1) / s) := by
    have h := deviation f u (track n) a.val a.property
    rw [ZMod.card] at h
    have z := split_sq (u a.val - top u a.val.1) (top u a.val.1 - c a.val.1) _ _ p q
    rw [sub_add_sub_cancel] at z
    exact z.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right ((div_le_iff₀ p).mpr (by rwa [mul_comm])) _) (add_nonneg p.le q.le))
  have h := sum_le_sum (s := univ) (fun a _ => est a)
  rw [← mul_sum,sum_site_real f (fun i => within f u i +
    Complex.normSq (top u i-c i) / s),sum_add_distrib,mul_left_comm,← mul_assoc] at h
  have d : (∑ i, Complex.normSq (top u i-c i) / s) = weight (fun i => top u i-c i) / s := by
    simp only [weight,div_eq_mul_inv,← sum_mul]
  rw [d] at h
  refine (to_lift f u c).trans ?_
  rw [add_assoc,mul_add]
  exact add_le_add (le_mul_of_one_le_left (errors_nn ..) (branch_ge _ qs)) h

theorem to_blanks (c : ℂ) {s : ℝ} (qs : 1 ≤ s) :
    weight (fun a => u a - flat f c a) ≤
    branchFactor n s * (errors f u + (∑ i, within f u i) +
      weight (fun i => top u i - c) / s) := to_origins f u (fun _ => c) qs

variable (h : Program.Field (ZMod n)) (v : Program.Wave (graph n) B)
open Program

omit [Fintype B] in
theorem mean_bound :
    weight (grad (component h v)) ≤ ∑ p, motion (v p) := by
  simp only [motion,cycle_energy,weight,grad]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun i _ => contraction h v i (i-1)

theorem field_bound {s : ℝ} (qs : 1 ≤ s) (bs : (baseRate n)⁻¹ ≤ s) :
    let c := avg (component h v)
    (∑ p, weight (fun i => top (v p) i - c * init h p)) / s ≤
      (∑ p, motion (v p)) + fieldCost h v := by
  dsimp only
  rw [div_le_iff₀ (zero_lt_one.trans_le qs),add_mul,add_comm ((∑ p, motion (v p))*s)]
  refine (Program.compare h v _).trans (add_le_add (le_mul_of_one_le_right (cost_nn ..) qs) ?_)
  refine (blank_variance _).trans ?_
  rw [mul_comm _ s]
  exact mul_le_mul bs (mean_bound h v) (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (zero_le_one.trans qs)

variable (F : Board (graph n) B)

theorem to_family {s : ℝ} (qs : 1 ≤ s) (bs : (baseRate n)⁻¹ ≤ s) :
    let c := avg (component h v)
    Program.norm (fun p a => v p a - family F h c p a) ≤
      branchFactor n s * Program.energy F h v := by
  let c := avg (component h v)
  have z := sum_le_sum (s := univ)
    (fun p _ => to_blanks (run F p) (v p) (c * init h p) qs)
  rw [← mul_sum,sum_add_distrib] at z
  have r : (∑ p, weight (fun i => top (v p) i - c * init h p) / s) ≤
      (∑ p, motion (v p)) + fieldCost h v := by
    simpa only [div_eq_mul_inv,← sum_mul] using field_bound h v qs bs
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (branch_ge _ qs)))
  have a := sum_le_sum (s := univ) (fun p _ => split_lower (run F p) (v p))
  rw [sum_add_distrib] at a
  unfold Program.energy
  linarith

theorem combined (o : orth h v F) {s : ℝ} (qs : 1 ≤ s) (bs : (baseRate n)⁻¹ ≤ s) :
    Program.norm v ≤ branchFactor n s * Program.energy F h v :=
  (nearest _ _ _ o _).trans (to_family h v F qs bs)

end ClockNetwork.Circle
