import Frontiers.path_capacity.extensions.GaussianConstants

/-! One-unit spacing gives a geometric tail on each half-line. -/
namespace ClockStationary
open Real Finset
noncomputable section

variable {I : Type} {r : ℝ}

def apart (s : Finset I) (x : I → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|

theorem side (s : Finset I) (x : I → ℝ) (sep : apart s x) (hr : 4/3 ≤ r)
    (p : ∀ i ∈ s, r ≤ x i) : (∑ i ∈ s, G (x i)) ≤ 201/200 * G r := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact mul_nonneg (by norm_num) (positive _).le
    obtain ⟨a,ha,minimal⟩ := s.exists_min_image x h
    have k : apart (s.erase a) x := fun i hi j hj =>
      sep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
    have b (i) (hi : i ∈ s.erase a) : r+1 ≤ x i := by
      obtain ⟨u,v⟩ := mem_erase.mp hi
      have e := sep i v a ha u
      rw [abs_of_nonneg (sub_nonneg.mpr (minimal i v))] at e
      linarith [p a ha]
    have m := ih _ (erase_ssubset ha) k (by linarith : 4/3 ≤ r+1) b
    rw [← s.add_sum_erase _ ha]
    linarith only [m,fall hr,down (by linarith : 0 ≤ r) (p a ha)]

theorem tails (s : Finset I) (x : I → ℝ) (sep : apart s x) (hr : 4/3 ≤ r)
    (p : ∀ i ∈ s, r ≤ |x i|) : (∑ i ∈ s, G (x i)) ≤ 201/100 * G r := by
  classical
  let f := fun i => 0 ≤ x i
  have k := side (s.filter f) x (r := r)
    (fun i hi j hj => sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) hr
    (fun i hi => (p i (mem_filter.mp hi).1).trans_eq (abs_of_nonneg (mem_filter.mp hi).2))
  have l := side (s.filter (fun i => ¬f i)) (fun i => -x i) (r := r)
    (by
      intro i hi j hj h
      rw [neg_sub_neg,abs_sub_comm]
      exact sep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h) hr
    (fun i hi => (p i (mem_filter.mp hi).1).trans_eq
      (abs_of_nonpos (le_of_not_ge (mem_filter.mp hi).2)))
  have e (i) : G (-x i) = G (x i) := by simp [G]
  simp only [e] at l
  rw [← sum_filter_add_sum_filter_not s f]
  linarith only [k,l]

end
end ClockStationary
