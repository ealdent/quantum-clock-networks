import Formal.ClockProfileVisibility

/-!
A fully analytic six-site contrast test. On a path from the
minimum profile to the maximum, at least one intermediate
value improves the extremal bound for a list in [m,6m].
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

theorem short_rank (a : Shape n) : rank a < n := by
  obtain ⟨k,d⟩ := vacancy a.property
  have h : k ∉ ClockNetwork.active a.val := fun e => mem_active.mp e d
  simpa only [ZMod.card] using card_lt_univ_of_notMem h

theorem simple_bound (a : Shape n) :
    profile n 1 a ≤ n * profile n 1 (start n) := by
  have b : profile n 1 a ≤ ((rank a:ℝ) + 1) * profile n 1 (start n) := by
    have k := path a
    induction k with
    | start =>
      exact le_mul_of_one_le_left (positive ..).le (le_add_of_nonneg_left (by positivity))
    | step _ e p ih =>
      rw [p,Nat.cast_add,Nat.cast_one]
      linarith [edge_bound 1 one_pos e]
  have d : (rank a:ℝ) + 1 ≤ n := by exact_mod_cast short_rank a
  exact b.trans (mul_le_mul_of_nonneg_right d (positive ..).le)

theorem intermediate_value {a : Shape n}
    (h : 2*profile n 1 (start n) ≤ profile n 1 a) :
    ∃ i, 2*profile n 1 (start n) ≤ profile n 1 i ∧
      profile n 1 i ≤ 3*profile n 1 (start n) := by
  by_contra! g
  have z : ∀ x, profile n 1 x < 2*profile n 1 (start n) := by
    apply propagate
    · linarith [positive (n:=n) 1 (start n)]
    intro i j hi m
    by_contra! k
    linarith [edge_bound 1 one_pos (reverse m),g j k]
  exact h.not_gt (z a)

theorem cost_six : baseRate 6 = 1 := by
  norm_num [baseRate,Real.sin_pi_div_six]

theorem count_six : Circle.multiplicity 6 = 16 := by
  rw [Circle.multiplicity,show Nat.choose 6 2 = 15 by decide]
  norm_num

variable [Fact (2 < 6)]

theorem six_visibility : (25:ℝ)/49 ≤ visibility 6 := by
  rw [visibility,cost_six,contrast,count_six]
  let v := profile 6 1
  let m := v (start 6)
  let S := ∑ i, v i
  have lo (i) : m ≤ v i := at_least 1 one_pos i
  have hi (i) : v i ≤ 6*m := by simpa only [Nat.cast_ofNat] using simple_bound i
  have h (c : ℝ) :
      ∑ i, (v i - m) * (c*m - v i) = (1+c)*m*S - 16*c*m^2 - 1 := by
    have d (i) : (v i - m)*(c*m - v i) = (1+c)*m*v i - c*m^2 - v i^2 := by ring
    simp only [d,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,size,count_six,
      show ∑ i, v i^2 = 1 from unit 1]
    unfold S
    ring
  change (25:ℝ)/49 ≤ S^2 / 16
  by_cases a : ∃ i, 2*m ≤ v i
  · obtain ⟨j,k⟩ := a
    obtain ⟨i,s,t⟩ := intermediate_value k
    change 2*m ≤ v i at s
    change v i ≤ 3*m at t
    have g : 4*m^2 ≤ (v i-m)*(6*m-v i) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr t),
        mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ m from (positive ..).le)]
    have b := g.trans (single_le_sum
      (fun i _ => mul_nonneg (sub_nonneg.mpr (lo i)) (sub_nonneg.mpr (hi i))) (mem_univ i))
    rw [h 6] at b
    nlinarith only [b,sq_nonneg (200*m-7*S)]
  have b := sum_nonneg (s:=univ) fun i _ =>
    mul_nonneg (sub_nonneg.mpr (lo i))
      (sub_nonneg.mpr (show v i ≤ 2*m from (lt_of_not_ge (fun k => a ⟨i,k⟩)).le))
  rw [h 2] at b
  nlinarith only [b,sq_nonneg (64*m-3*S)]

end ClockNetwork.Resonance
