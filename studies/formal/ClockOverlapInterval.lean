import Formal.ClockOverlapSharpCut

/-! The exact interval for new-record weight. The baseline B may
be any table fitting the data. Its rows and columns need not have
the same marginal. The two extremal totals are independent of that
choice of B. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

variable {B K J c : Table V} {seen : V → V → Prop}

theorem scaled (h : Nonneg c) (f : Free c J) {p : ℝ} (l : 0 ≤ p) (r : p ≤ 1) :
    Free c (p • J) := by
  constructor
  · intro i j
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [f.skew i j,mul_neg]
  · intro i
    simp only [row,Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact mul_eq_zero_of_right p (f.zero i)
  · intro i j
    exact (mul_le_mul_of_nonneg_left (f.le i j) l).trans (mul_le_of_le_one_left (h i j) r)

theorem partial_fee (a : Nonneg c) (o : V) (yes : V → Prop)
    {z : ℝ} (l : 0 ≤ z) (r : z ≤ fee o yes c) :
    ∃ J, Free c J ∧ score o yes J = z := by
  by_cases k : z = 0
  · exact ⟨0,origin a,by simp [score,k]⟩
  have pos := lt_of_lt_of_le (lt_of_le_of_ne l (Ne.symm k)) r
  obtain ⟨J,_,f,e,_⟩ := sharp a o yes
  let p := z / fee o yes c
  refine ⟨p • J,scaled a f (div_nonneg l pos.le) ((div_le_one pos).mpr r),?_⟩
  have t : score o yes (p • J) = p * score o yes J := by
    rw [score,score,mul_sum]
    exact sum_congr rfl fun i _ => by split <;> simp
  exact t.trans (by rw [e]; exact div_mul_cancel₀ z pos.ne')

theorem together (o : V) (yes : V → Prop) (K : Table V) :
    score o yes K + score o (fun y => ¬yes y) K = row K o := by
  rw [score,score,row,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases k : yes i <;> simp [k]

theorem high (b : Nonneg B) (t : Fits B seen K) (o : V) (yes : V → Prop) :
    score o yes K ≤ score o yes B + fee o yes (room B seen) := by
  have u := at_most (room_nonneg b seen) (diff t) o yes
  have e := score_add o yes B (K-B)
  rw [add_sub_cancel] at e
  exact e.trans_le (add_le_add_left u _)

theorem raise_to (b : Nonneg B) (o : V) (yes : V → Prop) {z : ℝ}
    (l : score o yes B ≤ z) (r : z ≤ score o yes B + fee o yes (room B seen)) :
    ∃ K, Fits B seen K ∧ score o yes K = z := by
  obtain ⟨J,f,u⟩ := partial_fee (room_nonneg b seen) o yes (sub_nonneg.mpr l)
    (by linarith : z - score o yes B ≤ _)
  exact ⟨_,restore b f,by rw [score_add,u,add_sub_cancel]⟩

theorem attainable (b : Nonneg B) (seen : V → V → Prop) (o : V) (yes : V → Prop) (z : ℝ) :
    (∃ K, Fits B seen K ∧ score o yes K = z) ↔
    score o yes B - fee o (fun y => ¬yes y) (room B seen) ≤ z ∧
    z ≤ score o yes B + fee o yes (room B seen) := by
  constructor
  · rintro ⟨K,t,rfl⟩
    exact ⟨by linarith [high b t o (fun y => ¬yes y),t.same o,together o yes K,together o yes B],
      high b t o yes⟩
  · rintro ⟨l,r⟩
    rcases le_total (score o yes B) z with t|t
    · exact raise_to b o yes t r
    obtain ⟨K,f,e⟩ := raise_to (seen := seen) b o (fun y => ¬yes y) (z := row B o - z)
      (by linarith [together o yes B]) (by linarith [together o yes B])
    exact ⟨K,f,by linarith [f.same o,together o yes K]⟩

theorem larger (b : Nonneg B) (seen : V → V → Prop) (o : V) (yes : V → Prop) :
    (∃ K, Fits B seen K ∧ score o yes B < score o yes K) ↔ Bypass (room B seen) 0 o yes := by
  rw [bypass_iff (origin (room_nonneg b seen))]
  have z : score o yes 0 = 0 := by simp [score]
  constructor
  · rintro ⟨K,t,u⟩
    have e := score_add o yes B (K-B)
    rw [add_sub_cancel] at e
    exact ⟨_,diff t,by linarith⟩
  · rintro ⟨J,f,u⟩
    exact ⟨_,restore b f,by rw [score_add]; linarith⟩

end ClockNetwork.Overlap.Network
