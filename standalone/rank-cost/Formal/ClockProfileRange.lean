import Formal.ClockDispersion

/-!
Bound a change of amplitude on a single edge by summing the
eigenvalue equation on a level set. A path from the blank shape
then controls the entire profile uniformly in the number of shapes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

def difference (v : Shape n → ℝ) (a b : Shape n) := if move a b then v a - v b else 0

theorem antisymmetric (v : Shape n → ℝ) (a b : Shape n) :
    difference v a b = -difference v b a := by
  by_cases h : move a b
  · simp [difference,h,reverse h]
  simp [difference,h,mt reverse h]

theorem internal (v : Shape n → ℝ) (s : Finset (Shape n)) :
    ∑ a ∈ s, ∑ b ∈ s, difference v a b = 0 := by
  have d : ∑ a ∈ s, ∑ b ∈ s, difference v a b = -(∑ a ∈ s, ∑ b ∈ s, difference v a b) := by
    calc
      _ = ∑ b ∈ s, ∑ a ∈ s, difference v a b := sum_comm
      _ = ∑ a ∈ s, ∑ b ∈ s, -difference v a b :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => antisymmetric ..
      _ = _ := by simp only [sum_neg_distrib]
  linarith

variable (r : ℝ) (h : 0 < r)
include h

theorem across (s : Finset (Shape n)) :
    ∑ a ∈ s, ∑ b ∈ sᶜ, difference (profile n r) a b ≤ r * profile n r (start n) := by
  let v := profile n r
  have g (a : Shape n) : ∑ b, difference v a b ≤ rate n r * v a := by
    rw [show rate n r * v a = action r v a from (profile_eq r a).symm]
    exact le_add_of_nonneg_left (mul_nonneg
      (by unfold pin; split; exact h.le; exact le_rfl) (positive ..).le)
  have k := sum_le_sum (s:=s) fun i _ => g i
  rw [← mul_sum] at k
  have c : ∑ a ∈ s, ∑ b, difference v a b =
      ∑ a ∈ s, ∑ b ∈ sᶜ, difference v a b := by
    conv_lhs =>
      arg 2; ext a
      rw [← sum_add_sum_compl s]
    rw [sum_add_distrib,internal,zero_add]
  rw [c] at k
  rw [← sum_rule]
  exact k.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => (positive ..).le))
    (rate_pos _ h).le)

theorem edge_bound {a b : Shape n} (m : move a b) :
    profile n r a - profile n r b ≤ r * profile n r (start n) := by
  let v := profile n r
  by_cases f : v a ≤ v b
  · exact (sub_nonpos.mpr f).trans (mul_pos h (positive ..)).le
  let s := univ.filter (fun i => v a ≤ v i)
  have g (x : Shape n) (k : x ∈ s) (y : Shape n) (d : y ∈ sᶜ) :
      0 ≤ difference v x y := by
    have p : v a ≤ v x := (mem_filter.mp k).2
    have t : ¬v a ≤ v y := fun h' => mem_compl.mp d (mem_filter.mpr ⟨mem_univ _,h'⟩)
    unfold difference; split
    · exact sub_nonneg.mpr ((lt_of_not_ge t).le.trans p)
    exact le_rfl
  have i : a ∈ s := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  have j : b ∈ sᶜ := mem_compl.mpr fun k => f (mem_filter.mp k).2
  rw [show profile n r a - profile n r b = difference v a b from (if_pos m).symm]
  exact (single_le_sum (g a i) j).trans ((single_le_sum (fun x k => sum_nonneg (g x k)) i).trans
    (across r h s))

theorem profile_bound (a : Shape n) :
    profile n r a ≤ (1 + (n:ℝ)*r) * profile n r (start n) := by
  have b : profile n r a ≤ (1 + (rank a:ℝ)*r) * profile n r (start n) := by
    have k := path a
    induction k with
    | start =>
      exact le_mul_of_one_le_left (positive ..).le (le_add_of_nonneg_right (by positivity))
    | step _ e p ih =>
      rw [p,Nat.cast_add,Nat.cast_one]
      linarith [edge_bound r h e]
  have d : rank a ≤ n := by
    simpa only [ZMod.card] using card_le_univ (ClockNetwork.active a.val)
  exact b.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d) h.le)) (positive ..).le)

theorem lower :
    (r / Circle.multiplicity n) / (1 + n*r) ≤ rate n r := by
  have d := sum_le_sum (s:=univ) fun a _ => profile_bound (n:=n) r h a
  rw [sum_const,card_univ,nsmul_eq_mul,size] at d
  have k := mul_le_mul_of_nonneg_left d (rate_pos (n:=n) r h).le
  rw [sum_rule,← mul_assoc (Circle.multiplicity n),← mul_assoc] at k
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (multiplicity_pos n)]
  nlinarith only [le_of_mul_le_mul_right k (positive ..)]

end ClockNetwork.Resonance
