import ClockFlow.BinaryRead

/-! One underrepresented word in the vacuum distribution gives
both a forward information bound and a reverse reliability bound. -/
noncomputable section
namespace ClockFlow.Signal
open Real Set Finset
variable {p q r u v a b C L G H : ℝ}

structure Limits (p q L : ℝ) : Prop where
  both : ∃ s t, s+t=2*L ∧ info p q ≤ s ∧ info p q ≤ t

theorem Limits.price (h : Limits p q L) : info p q ≤ L := by
  obtain ⟨s,t,y,i,j⟩ := h.both
  linarith

theorem spend {x y : ℝ} (z : ℝ) :
    (z-2*π*(x*p+y*q)) - (z-2*π*((x+a)*p+(y+b)*q)) = 2*(π*(a*p+b*q)) := by
  ring

variable {D : Type*} [Fintype D] [Nonempty D] {f g w z : D → ℝ}

theorem small_word (h : ∑ i, g i = 1) : ∃ i, g i ≤ (Fintype.card D:ℝ)⁻¹ := by
  by_contra! m
  have k := Finset.sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => m i)
  have l : (0:ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  rw [h,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ l.ne'] at k
  exact lt_irrefl _ k

theorem readout (h : ∑ i, g i = 1) (i : ∀ j, 0 < g j)
    (k : ∀ j, f j < 1) (p : (Fintype.card D:ℝ)⁻¹ ≤ v) (good : ∀ j, v ≤ f j)
    (write : ∀ j, Limits (f j) (g j) (w j)) (undo : ∀ j, Limits (g j) (f j) (z j)) :
    ∃ j, info v (Fintype.card D:ℝ)⁻¹ ≤ w j ∧ info (Fintype.card D:ℝ)⁻¹ v ≤ z j := by
  obtain ⟨j,a⟩ := small_word h
  obtain ⟨b,c⟩ := outward (i j) (k j) a p (good j)
  exact ⟨j,b.trans (write j).price,c.trans (undo j).price⟩

theorem reliable (a : p ∈ Ioo (0:ℝ) 1) (b : q ∈ Ioo (0:ℝ) 1)
    (k : info p q ≤ C) :
    -(1-p)*log (1-q) ≤ C+log 2 := by
  have l := nonneg a (y := show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 from
    ⟨by norm_num,by norm_num⟩)
  unfold info at l k
  rw [show (1:ℝ)-1/2=1/2 by norm_num,one_div,log_inv] at l
  linarith [mul_nonpos_of_nonneg_of_nonpos a.1.le (log_nonpos b.1.le b.2.le)]

end ClockFlow.Signal
