import Formal.ClockArmCost
import Formal.ClockHeightMoments

/-!
Count occupied sites and directly evaluate the discrete gradient
energy of the harmonic profile.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable (t : ZMod n)
theorem count {k i : ℕ} (p : k < n) (a : i < k) :
    (active (rowAt t k i)).card = k := by
  have h : 0 < k := by omega
  induction k, h using Nat.le_induction generalizing i with
  | base =>
    have b := (first_write t).1.size
    rw [active_blank,card_empty,zero_add] at b
    rw [show i = 0 by omega]
    exact b
  | succ k h ih =>
    by_cases q : i = k
    · subst i
      have r : k-1 < k := by omega
      have b := (next_write t p r (.inr ⟨rfl,rfl⟩)).1.size
      rw [ih (by omega) r,show k-1+1 = k by omega] at b
      exact b
    have r : i < k := by omega
    have b := (next_write t p r (.inl ⟨rfl,rfl⟩)).1.size
    rw [ih (by omega) r] at b
    exact b

omit [NeZero n] [Fact (2 < n)] in
section
variable (F : ℕ → ℕ → ℂ) (z : ℂ)

theorem cost_layer {k : ℕ} (p : 0 < k)
    (a : ∀ i, i < k → F k i = height k * z)
    (b : ∀ i, i < k+1 → F (k+1) i = height (k+1) * z) :
    outlay F k = (2/(k:ℝ)) * Complex.normSq z := by
  have h : (k:ℝ) ≠ 0 := by positivity
  have d (i : ℕ) (r : i ∈ range k) :
      rise F k i = (2/(k:ℝ)^2) * Complex.normSq z := by
    have e := mem_range.mp r
    have w : height (k+1) - height k = 1 / (k:ℝ) := by rw [step p,add_sub_cancel_left]
    rw [rise,b i (by omega),b (i+1) (by omega),a _ e,← sub_mul,← Complex.ofReal_sub,w,
      Complex.normSq_mul,Complex.normSq_ofReal]
    ring
  rw [outlay,sum_congr rfl d,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem cost_all {m : ℕ} (p : 0 < m)
    (a : ∀ k, k ≤ m → ∀ i, i < k → F k i = height k * z) :
    total F m = (2 * height m - 1) * Complex.normSq z := by
  induction m, p using Nat.le_induction with
  | base =>
    rw [total,a 1 le_rfl 0 (by decide),height_one]
    norm_num [outlay]
  | succ m p ih =>
    have k : total F (m+1) = total F m + outlay F m := by rw [total,total,sum_range_succ,add_assoc]
    rw [k,ih (fun j r => a j (by omega)),cost_layer F z p (a m (by omega)) (a _ le_rfl),step p]
    ring
end

end ClockNetwork.Layer
