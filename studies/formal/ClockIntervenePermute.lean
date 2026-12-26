import Formal.ClockInterveneRandomize

/-! Sample d distinct clock labels uniformly without replacement. The second moment depends only on m and d for any zero-sum list of unit phases. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Budget
open scoped Classical
open Bridge Harmonics
variable {m d l : ℕ}
abbrev Shuffle (m : ℕ) := Equiv.Perm (Fin m)
def count (m : ℕ) := (Fintype.card (Shuffle m) : ℝ)

theorem count_pos (m : ℕ) : 0 < count m := by
  exact Nat.cast_pos.mpr Fintype.card_pos

def kernel (v : Fin m → ℂ) (x y : Fin m) : ℝ :=
  ∑ σ : Shuffle m, (v (σ x)*conj (v (σ y))).re

theorem diagonal {v : Fin m → ℂ} (u : ∀ i, ‖v i‖ = 1) (x : Fin m) :
    kernel v x x = count m := by
  simp [kernel,mul_conj',u,count]

theorem balance {v : Fin m → ℂ} (h : ∑ i, v i = 0) (x : Fin m) :
    ∑ y, kernel v x y = 0 := by
  unfold kernel
  rw [sum_comm]
  refine sum_eq_zero fun σ _ => ?_
  rw [← re_sum,← mul_sum,← map_sum,Equiv.sum_comp σ v,h,map_zero,mul_zero,zero_re]

theorem swap (v : Fin m → ℂ) {x y z : Fin m} (a : x ≠ y) (b : x ≠ z) :
    kernel v x y = kernel v x z := by
  symm
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap y z))
  intro σ
  simp [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne a b]

theorem off {v : Fin m → ℂ} (u : ∀ i, ‖v i‖ = 1) (h : ∑ i, v i = 0)
    {x y : Fin m} (k : x ≠ y) :
    ((m:ℝ)-1)*kernel v x y = - count m := by
  have a : 1 ≤ m := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt x.isLt)
  have e := balance h x
  rw [← add_sum_erase _ _ (mem_univ x),diagonal u] at e
  have p : ∑ j ∈ univ.erase x, kernel v x j = ((m:ℝ)-1)*kernel v x y := by
    rw [sum_congr rfl (g := fun _ => kernel v x y)
      (fun j l => swap v (mem_erase.mp l).1.symm k)]
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ x),card_univ,
      Fintype.card_fin,Nat.cast_sub a,Nat.cast_one]
  linarith

theorem row_sum {v : Fin m → ℂ} (u : ∀ i, ‖v i‖ = 1) (h : ∑ i, v i = 0)
    (a : Fin d ↪ Fin m) (i : Fin d) :
    ∑ j, ((m:ℝ)-1)*kernel v (a i) (a j) = ((m:ℝ)-d)*count m := by
  have k : 1 ≤ d := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt i.isLt)
  rw [← add_sum_erase _ _ (mem_univ i),diagonal u]
  rw [sum_congr rfl (g := fun _ => -count m) (fun j l =>
    off u h (fun w => (mem_erase.mp l).1 (a.injective w.symm)))]
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin,Nat.cast_sub k,Nat.cast_one]
  ring

theorem moment {v : Fin m → ℂ} (u : ∀ i, ‖v i‖ = 1) (h : ∑ i, v i = 0)
    (a : Fin d ↪ Fin m) :
    ((m:ℝ)-1) * ∑ σ : Shuffle m, ‖∑ i, v (σ (a i))‖^2 =
      d*((m:ℝ)-d)*count m := by
  have sq (σ : Shuffle m) : ‖∑ i, v (σ (a i))‖^2 =
      ∑ i, ∑ j, (v (σ (a i))*conj (v (σ (a j)))).re := by
    simp only [← re_sum,← mul_sum,← sum_mul,← map_sum,mul_conj,normSq_eq_norm_sq,ofReal_re]
  simp only [sq]
  rw [sum_comm]
  conv_lhs =>
    arg 2
    arg 2
    ext
    rw [sum_comm]
  change _ * ∑ i, ∑ j, kernel v (a i) (a j) = _
  simp only [mul_sum,row_sum u h a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Budget
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
