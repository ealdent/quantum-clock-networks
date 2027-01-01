import ModularTime.AreaShared
import ModularTime.AreaHeating

/-! Randomize copy names before the first interaction. A single cyclic
shift is enough to control the expected heating of each schedule even
when some individual copies have very large occupation. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Real Finset

variable {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] {E C D : ℝ}
  {e t : Fin m → ι → ℝ} {a : ι → ℝ}

omit [NeZero m] in
theorem mean_mode (ha : ∀ i, 1 ≤ a i) (he : ∀ k i, 0 ≤ e k i)
    (hb : ∑ k, ∑ i, a i*e k i ≤ m*E) (i : ι) : ∑ k, e k i ≤ m*E := by
  apply le_trans _ hb
  exact sum_le_sum fun k _ =>
    (le_mul_of_one_le_left (he k i) (ha i)).trans
      (single_le_sum (f:=fun j => a j*e k j)
        (fun j _ => mul_nonneg (zero_le_one.trans (ha j)) (he k j)) (mem_univ _))

theorem rotate
    (hb : ∑ k, ∑ i, a i*e k i ≤ m*E) (k : Fin m) :
    ∑ l, ∑ i, a i * e (l+k) i ≤ m*E := by
  exact (Equiv.sum_comp (Equiv.addRight k) (fun l => ∑ i, a i * e l i)).le.trans hb

theorem mean_load (L : Fin m → ι → ℝ)
    (ha : ∀ i, 1 ≤ a i) (he : ∀ k i, 0 ≤ e k i)
    (hb : ∑ k, ∑ i, a i*e k i ≤ m*E)
    (hc : 0 ≤ C) (hl : ∀ k i, L k i ≤ C*(2+e k i)) (k : Fin m) (i : ι) :
    ∑ s, L (s+k) i ≤ m*(C*(2+E)) := by
  refine (Equiv.sum_comp (Equiv.addRight k) (fun l => L l i)).le.trans ?_
  refine (sum_le_sum (s:=univ) (fun l _ => hl l i)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (mean_mode ha he hb i) hc]

theorem shift_heat (L : Fin m → ι → ℝ)
    (ha : ∀ i, 1 ≤ a i) (he : ∀ k i, 0 ≤ e k i)
    (hb : ∑ k, ∑ i, a i*e k i ≤ m*E)
    (hc : 0 ≤ C) (hl : ∀ k i, L k i ≤ C*(2+e k i))
    (ht : ∀ k i, 0 ≤ t k i) (hD : ∑ k, ∑ i, t k i*(C*(2+E)) ≤ D) :
    (∑ s, ∑ k, ∑ i, t k i*L (s+k) i) / m ≤ D := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [div_le_iff₀ hm, mul_comm D, sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hD hm.le)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mean_load L ha he hb hc hl k i) (ht k i)

end ModularTime.Gowdy.Design.Charge
