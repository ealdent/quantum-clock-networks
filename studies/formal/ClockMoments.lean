import Formal.ClockTilt

/-!
Weighted counts of the two routes to the opposite site. Every record
is counted with the squared distance of its particle from the sender.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

omit [NeZero n] [Fact (2 < n)] in
section

theorem square_binom (d : ℕ) :
    (∑ s ∈ range d, s^2) = 2*d.choose 3 + d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih,show d.succ.choose 3 = d.choose 2+d.choose 3 from
      Nat.choose_succ_succ d 2,show d.succ.choose 2 = d.choose 1+d.choose 2 from
      Nat.choose_succ_succ d 1,Nat.choose_one_right]
    have h : 2*d.choose 2+d=d^2 := by
      apply Nat.cast_injective (R:=ℝ)
      push_cast; linarith [choose_two d]
    linarith

theorem moment (n k : ℕ) (h : k ≤ n) :
    (∑ v : Fin n, if v.val < k then v.val^2 else 0) = 2*k.choose 3 + k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun v => if v < k then v^2 else 0),← sum_filter,← square_binom]
  have e : (range n).filter (· < k) = range k := by
    ext; simp only [mem_filter,mem_range]; omega
  rw [e]

theorem stars (n d k : ℕ) :
    (∑ g : Gap n, (lo g+1-d).choose (k+1)) = (n+1-d).choose (k+3) := by
  have inner (m : ℕ) : (∑ a : Fin m, (a.val+1-d).choose (k+1)) = (m+1-d).choose (k+2) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => (a+1-d).choose (k+1))]
    exact hockey ..
  rw [Fintype.sum_sigma]
  simp only [lo,inner]
  rw [Fin.sum_univ_eq_sum_range (fun b => (b+1-d).choose (k+2))]
  exact hockey n d (k+1)

theorem stars_back (n d k : ℕ) :
    (∑ g : Gap n, (n-(d+hi g)).choose (k+1)) = (n+1-d).choose (k+3) := by
  rw [← stars]
  let e : Gap n ≃ Gap n := ⟨mirror,mirror,mirror_twice,mirror_twice⟩
  apply Fintype.sum_equiv e
  intro g
  have l := margins g
  exact congrArg (fun x => Nat.choose x (k+1)) (show n-(d+hi g) = (n-1-hi g)+1-d by omega)

def routeMoment (m : ℕ) := 2*(m+1).choose 5 + (m+1).choose 4

theorem polynomial (m : ℕ) :
    120 * (routeMoment m : ℝ) = ((m:ℝ)^3 - m) * (m-2:ℝ) * (2*m-1) := by
  have w (u : ℕ) : ((u+1).choose 4:ℝ) * 4 = (u^3 - (u:ℝ)) / 6 * (u-2:ℝ) := by
    by_cases q : u < 2
    · interval_cases u <;> norm_num [Nat.choose]
    have a := Nat.choose_succ_right_eq (u+1) 3
    have d := congrArg (Nat.cast (R:=ℝ)) a
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ u+1)] at d
    norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at d
    rw [show (u^3 - (u:ℝ)) / 6 = ((u+1).choose 3:ℝ) by linarith [choose_three u]]
    linarith
  by_cases q : m < 3
  · interval_cases m <;> norm_num [routeMoment,Nat.choose]
  have d := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (m+1) 4)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 4 ≤ m+1)] at d
  norm_num only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at d
  unfold routeMoment
  push_cast
  linear_combination 48*d + (12*m-6)*w m

end

variable {i j : ZMod n} {m : ℕ}

omit [Fact (2 < n)] in
theorem tilted_direct (g : Gap n) (p : n = 2*m) (h : pos i j = m) :
    (∑ t, if direct t g i j then (radius i t)^2 else 0) =
      2*(lo g+1-m).choose 3 + (lo g+1-m).choose 2 := by
  have k := margins g
  refine Eq.trans ?_ (moment n _ (by omega))
  refine Fintype.sum_equiv (inCoord i) _ _ fun t => ?_
  change (if direct t g i j then _ else _) = if pos t i < lo g+1-m then (pos t i)^2 else 0
  unfold direct
  split_ifs <;> first | omega | rw [symmetric,radius_small _ _ (by omega)]

omit [Fact (2 < n)] in
theorem tilted_reverse (g : Gap n) (p : n = 2*m) (h : pos j i = m) :
    (∑ t, if reverse t g i j then (radius i t)^2 else 0) =
      2*(n-(m+hi g)).choose 3 + (n-(m+hi g)).choose 2 := by
  have k := margins g
  refine Eq.trans ?_ (moment n _ (by omega))
  refine Fintype.sum_equiv (outCoord i) _ _ fun t => ?_
  change (if reverse t g i j then _ else _) = if pos i t < n-(m+hi g) then (pos i t)^2 else 0
  unfold reverse
  split_ifs <;> first | omega | rw [radius_small _ _ (by omega)]

omit [Fact (2 < n)] in
theorem tilted_arrivals (e : i ≠ j) (p : n = 2*m) (h : pos i j = m) :
    (∑ t, ∑ g : Gap n, if direct t g i j ∨ reverse t g i j then (radius i t)^2 else 0) =
      2*routeMoment m := by
  have q : pos j i = m := by have := pos_rev e; omega
  have dis (t) (g : Gap n) :
      (if direct t g i j ∨ reverse t g i j then (radius i t)^2 else 0) =
      (if direct t g i j then (radius i t)^2 else 0) +
      (if reverse t g i j then (radius i t)^2 else 0) := by
    by_cases a : direct t g i j
    · have z : ¬reverse t g i j := fun l => exclusive e a l
      simp [a,z]
    simp [a]
  rw [sum_comm]
  simp only [dis,sum_add_distrib,fun g => tilted_direct g p h,fun g => tilted_reverse g p q,← mul_sum]
  rw [stars n m 2,stars n m 1,stars_back n m 2,stars_back n m 1,show n+1-m=m+1 by omega,
    routeMoment]
  norm_num; ring

end ClockNetwork.Circle
