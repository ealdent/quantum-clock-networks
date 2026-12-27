import Formal.ClockInterveneJoint

/-! A clock-only effect which conditions a stationary composite onto
the ready device must access both unit and double energy gaps. This
gives a lower bound for the full device state, not just one statistic. -/
noncomputable section
namespace ClockNetwork.Intervene.Relay
open scoped ComplexConjugate
open StillModel StillModel.Site StillGround Complex Finset

variable {Y : Type} [Fintype Y]

def marker (n : Level) := history false false 0 n

theorem marker_comm (n : Level) (x y : Bits) :
    comm (marker n) x y = -(n.val : ℂ) * marker n x y := by
  unfold marker
  rw [history_stationary false false]
  simp [clockEnergy]

theorem marker_value (n : Level) :
    inner (marker n) (dm (encode ready)) =
    if n = 1 then 1/8 else 1/16 := by
  have h (m : Level) :
      bracket (band false false m) (encode ready) = conj (part m false false) := by
    have u := mass_eq (encode ready)
    rw [encoded_norm,ready_size,ofReal_one] at u
    calc
      _ = conj (part m false false) * bracket (encode ready) (encode ready) := by
        simp only [bracket,Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        change conj (encode (part m) x) * encode ready x = _
        simp only [encode,ready]
        cases x X₁ <;> cases x X₂ <;> simp
        ring
      _ = _ := by rw [u,mul_one]
  have k : inner (marker n) (dm (encode ready)) =
      bracket (band false false 0) (encode ready) *
      conj (bracket (band false false n) (encode ready)) := by
    simp only [inner,marker,history,dm,bracket,map_sum,Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun y _ => by rw [map_mul,map_mul,starRingEnd_self_apply]; ring
  rw [k,h,h]
  fin_cases n <;> norm_num [part,sign,map_ofNat,show (2:Level) ≠ 1 by decide]

theorem marker_detects (n : Level) :
    inner (marker n) (dm (encode ready)) ≠ 0 := by
  rw [marker_value]
  split <;> norm_num

theorem required_gap {E : Y → ℝ} {ρ : Y → Y → Kernel} (s : Whole E ρ)
    (R : Sector.Table Y) (n : Level) (h : inner (marker n) (conditional ρ R) ≠ 0) :
    ∃ k l, E k - E l = n.val := by
  by_contra! no
  have z (k l : Y) : inner (marker n) (ρ k l) = 0 := by
    have a : inner (marker n) (comm (ρ k l)) =
        ((E l:ℂ) - E k) * inner (marker n) (ρ k l) := by
      simp only [inner,s k l,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have b : inner (comm (marker n)) (ρ k l) =
        -(n.val:ℂ) * inner (marker n) (ρ k l) := by
      simp only [inner,marker_comm,map_mul,map_neg,map_natCast,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [transfer,b] at a
    have ne : -(n.val:ℂ) ≠ (E l:ℂ) - E k := by
      intro e
      apply no k l
      apply ofReal_injective
      push_cast
      linear_combination e
    by_contra g
    exact ne (mul_right_cancel₀ g a)
  apply h
  calc
    _ = ∑ x, ∑ k, ∑ y, ∑ l, R l k * (conj (marker n x y) * ρ k l x y) := by
      simp only [inner,conditional,Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    _ = ∑ k, ∑ l, R l k * inner (marker n) (ρ k l) := by
      simp only [inner,Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = 0 := by simp [z]

theorem three_levels {E : Y → ℝ} (h : ∃ k l, E k - E l = 1)
    (q : ∃ k l, E k - E l = 2) : 3 ≤ Fintype.card Y := by
  obtain ⟨a,b,x⟩ := h
  obtain ⟨c,d,y⟩ := q
  have ab : a ≠ b := by rintro rfl; linarith
  apply Fintype.two_lt_card_iff.mpr
  by_cases m : a = c ∨ b = c
  · by_cases n : a = d ∨ b = d
    · rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> linarith
    · exact ⟨a,b,d,ab,(not_or.mp n).1,(not_or.mp n).2⟩
  exact ⟨a,b,c,ab,(not_or.mp m).1,(not_or.mp m).2⟩

theorem clock_minimum {E : Y → ℝ} {ρ : Y → Y → Kernel} (s : Whole E ρ)
    (R : Sector.Table Y) (p : ℂ) (hp : p ≠ 0)
    (hit : conditional ρ R = p • dm (encode ready)) :
    3 ≤ Fintype.card Y := by
  have k (n : Level) := required_gap s R n (by
    rw [hit]
    have t : inner (marker n) (p • dm (encode ready)) =
        p * inner (marker n) (dm (encode ready)) := by
      simp only [inner,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [t]
    exact mul_ne_zero hp (marker_detects n))
  apply three_levels (E := E)
  · simpa using k 1
  · simpa using k 2

end ClockNetwork.Intervene.Relay
