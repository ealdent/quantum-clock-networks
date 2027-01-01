import SplitMomentCellBase

/-! # Counting ordered four-site tuples with no isolated center -/
noncomputable section
namespace ADM.Split.Moment.Four
open SplitLimit Cost Finset
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {n : ℕ} {x y z w : Site n}

def linked (x y z w : Site n) : Prop :=
  y ∈ overlaps x ∨ z ∈ overlaps x ∨ w ∈ overlaps x

/-- With a first adjacent pair, the remaining two centers are directly
adjacent or joined through that pair by a path of length at most three. -/
theorem remainder (hxy : y ∈ overlaps x) (hz : linked z x y w) (hw : linked w x y z) :
    w ∈ ball 12 z := by
  have he : Within 4 x y := mem_ball.mp hxy
  apply mem_ball.mpr
  rcases hz with hx|hy|hwz
  · have hzx : Within 4 z x := mem_ball.mp hx
    rcases hw with h|h|h
    · exact (hzx.add (Within.symm (mem_ball.mp h))).mono (by decide)
    · exact (hzx.add he).add (Within.symm (mem_ball.mp h))
    · exact (Within.symm (mem_ball.mp h)).mono (by decide)
  · have hzy : Within 4 z y := mem_ball.mp hy
    rcases hw with h|h|h
    · exact (hzy.add he.symm).add (Within.symm (mem_ball.mp h))
    · exact (hzy.add (Within.symm (mem_ball.mp h))).mono (by decide)
    · exact (Within.symm (mem_ball.mp h)).mono (by decide)
  exact (Within.mono (mem_ball.mp hwz) (by decide))

def adj (r : ℕ) (x y : Site n) : ℝ := if y ∈ ball r x then 1 else 0

theorem adj_nonneg (r : ℕ) (x y : Site n) : 0 ≤ adj r x y := by
  unfold adj
  split <;> norm_num

def pairings (x y z w : Site n) : ℝ :=
  adj 4 x y * adj 12 z w + adj 4 x z * adj 12 y w + adj 4 x w * adj 12 y z

theorem pairings_nonneg (x y z w : Site n) : 0 ≤ pairings x y z w := by
  unfold pairings
  exact add_nonneg (add_nonneg (mul_nonneg (adj_nonneg _ _ _) (adj_nonneg _ _ _))
    (mul_nonneg (adj_nonneg _ _ _) (adj_nonneg _ _ _)))
    (mul_nonneg (adj_nonneg _ _ _) (adj_nonneg _ _ _))

theorem covers (h : ¬Isolated x y z w) : 1 ≤ pairings x y z w := by
  have hl : linked x y z w ∧ linked y x z w ∧ linked z x y w ∧ linked w x y z := by
    simpa only [linked,Isolated,not_or,not_and_or,not_not] using h
  obtain ⟨hx,hy,hz,hw⟩ := hl
  have one {a b c d : Site n} (hab : b ∈ overlaps a) (hc : linked c a b d)
      (hd : linked d a b c) : adj 4 a b * adj 12 c d = 1 := by
    change b ∈ ball 4 a at hab
    rw [adj,adj,if_pos hab,if_pos (remainder hab hc hd),one_mul]
  have h₁ := mul_nonneg (adj_nonneg 4 x y) (adj_nonneg 12 z w)
  have h₂ := mul_nonneg (adj_nonneg 4 x z) (adj_nonneg 12 y w)
  have h₃ := mul_nonneg (adj_nonneg 4 x w) (adj_nonneg 12 y z)
  unfold pairings
  rcases hx with a|a|a
  · linarith [one a hz hw]
  · have hw' : linked w x z y := Or.imp_right Or.symm hw
    linarith [one a hy hw']
  have hy' : linked y x w z := Or.imp_right Or.symm hy
  have hz' : linked z x w y := Or.imp_right Or.symm hz
  linarith [one a hy' hz']

def pairs (n r : ℕ) : ℝ := ∑ x : Site n, ∑ y, adj r x y

theorem pairs_nonneg (n r : ℕ) : 0 ≤ pairs n r :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => adj_nonneg _ _ _

theorem pairs_bound (n r : ℕ) : pairs n r ≤ count n * ((2*(r:ℝ)+1)^3) := by
  have he (x : Site n) : (∑ y, adj r x y) ≤ (2*(r:ℝ)+1)^3 := by
    simpa [adj,←Finset.sum_filter] using
      (show ((ball r x).card:ℝ) ≤ (2*(r:ℝ)+1)^3 by exact_mod_cast card_ball r x)
  calc
    _ ≤ ∑ _x : Site n, (2*(r:ℝ)+1)^3 := Finset.sum_le_sum fun x _ => he x
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_site]

theorem sum_pairings (n : ℕ) :
    (∑ x : Site n, ∑ y, ∑ z, ∑ w, pairings x y z w) = 3 * (pairs n 4 * pairs n 12) := by
  have he : (∑ x : Site n, ∑ y : Site n, ∑ z : Site n, ∑ w : Site n, adj 4 x y * adj 12 z w) = pairs n 4 * pairs n 12 := by
    rw [pairs,pairs,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Finset.mul_sum]
  have hf : (∑ x : Site n, ∑ y : Site n, ∑ z : Site n, ∑ w : Site n, adj 4 x z * adj 12 y w) = pairs n 4 * pairs n 12 := by
    rw [←he]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
  have hg : (∑ x : Site n, ∑ y : Site n, ∑ z : Site n, ∑ w : Site n, adj 4 x w * adj 12 y z) = pairs n 4 * pairs n 12 := by
    rw [←hf]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
  simp only [pairings,Finset.sum_add_distrib,he,hf,hg]
  ring

/-- Three choices of the first partner and a radius twelve for the other pair. -/
theorem count_bound (n : ℕ) :
    (∑ x : Site n, ∑ y, ∑ z, ∑ w, pairings x y z w) ≤
      (3 * 9^3 * 25^3) * (count n)^2 := by
  rw [sum_pairings]
  have hn := count_pos n
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pairs_bound n 4) (pairs_bound n 12)
    (pairs_nonneg _ _) (by positivity)) (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  norm_num
  ring

#print axioms remainder
#print axioms adj_nonneg
#print axioms pairings_nonneg
#print axioms covers
#print axioms pairs_nonneg
#print axioms pairs_bound
#print axioms sum_pairings
#print axioms count_bound
end ADM.Split.Moment.Four
