import Formal.ClockOverlapDiagonal

/-! Two observable regimes. With every unordered edge weight
known, or with the stronger zero-energy law and a given total, the
one diagonal comparison fixes the whole ordered table. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

open Resident
open Resident.Ring (Legal coords stripe turn)
open Resident.Ring.Panel (shift)
variable {n : ℕ} [NeZero n] {B K : Table (Legal n)}

theorem subtract (k : Fin n) (B K : Table (Legal n)) :
    prob k (K-B) = prob k K - prob k B := by
  rw [prob,prob,prob,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem unique (h : 2 ≤ n) (u : Uniform K) (r : ∀ i, row K i = 0)
    (k : Fin n) (f : prob k K = 0) : K = 0 := by
  funext i j
  have a := diagnose h u k i
  have b := r i
  rw [split_row (separate h) u.1] at b
  change K i j = 0
  by_cases w : j = shift i
  · rw [w]
    linarith
  by_cases t : j = shift.symm i
  · rw [t]
    linarith
  exact u.1 _ _ w t

theorem uniform_difference (h : 2 ≤ n) {seen : Legal n → Legal n → Prop}
    (s : Fits B seen K) (t : OnCycle shift B) : Uniform (K-B) := by
  have r : OnCycle shift K := by
    intro i j a b
    have u := s.pairs i j
    have v : B j i = 0 := reverse t i j a b
    rw [t _ _ a b,v] at u
    linarith [s.pos i j,s.pos j i]
  have x : OnCycle shift (K-B) := by
    intro i j a b
    simp [r _ _ a b,t _ _ a b]
  have d := diff s
  have u (i : Legal n) : (K-B) (shift i) (shift (shift i)) = (K-B) i (shift i) := by
    have z := d.zero (shift i)
    rw [split_row (separate h) x,Equiv.symm_apply_apply,d.skew (shift i) i] at z
    linarith
  refine ⟨x,?_⟩
  intro i j
  by_cases a : j = shift i
  · subst j; exact u _
  by_cases b : j = shift.symm i
  · subst j
    rw [d.skew (shift i),d.skew i (shift.symm i)]
    simpa using congrArg Neg.neg (u (shift.symm i))
  rw [x i j a b]
  exact x _ _ (fun e => a (shift.injective e))
    (by simpa using mt shift.apply_eq_iff_eq_symm_apply.mp b)

theorem plus_unordered (h : 2 ≤ n) {seen : Legal n → Legal n → Prop} (s : Fits B seen K)
    (t : OnCycle shift B) (k : Fin n) (p : prob k K = prob k B) : K = B := by
  apply sub_eq_zero.mp
  exact unique h (uniform_difference h s t) (diff s).zero k (by rw [subtract,p,sub_self])

theorem row_total (h : 2 ≤ n) (t : Uniform K) (a : Legal n) :
    ∑ i, row K i = 2 * (n:ℝ) * row K a := by
  have m (i) : row K i = row K a := by
    rw [split_row (separate h) t.1,split_row (separate h) t.1,
      (constant h t i a).1,(constant h t i a).2]
  simp [m,Ring.count]

theorem short (h : 2 ≤ n) (t : Uniform K) (b : Uniform B) (k : Fin n)
    (q : ∑ i, row K i = ∑ i, row B i) (p : prob k K = prob k B) : K = B := by
  have u : Uniform (K-B) := by
    exact ⟨fun i j a d => by simp [t.1 _ _ a d,b.1 _ _ a d],
      fun i j => by simp [t.2,b.2]⟩
  have r (i) : row (K-B) i = 0 := by
    have e := q
    rw [row_total h t i,row_total h b i] at e
    simp only [row,Pi.sub_apply,sum_sub_distrib]
    exact sub_eq_zero.mpr (mul_left_cancel₀ (by positivity : 2 * (n:ℝ) ≠ 0) e)
  exact sub_eq_zero.mp (unique h u r k (by rw [subtract,p,sub_self]))

end ClockNetwork.Overlap.Network
