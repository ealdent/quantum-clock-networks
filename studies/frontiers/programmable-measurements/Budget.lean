import Frontiers.programmable_measurements.extensions.Relabel

/-! Reading the dimension result as logarithmic memory. -/
namespace ProgMenu
open ProgMeas Finset
noncomputable section

variable (d m : ℕ) [NeZero m]

omit [NeZero m] in
theorem saturated (h : d ≤ m) : exponent d m = (d^2-d)/2 := by
  unfold exponent
  rcases h.eq_or_lt with e|l
  · subst m
    by_cases a : d = 0
    · simp [a]
    simp [Nat.div_self (Nat.pos_of_ne_zero a)]
  · simp [Nat.div_eq_of_lt l,Nat.mod_eq_of_lt l]

theorem growing (hd : 2 ≤ d) (hm : 2 ≤ m) : 0 < exponent d m := by
  rcases le_or_gt d m with sm|big
  · rw [saturated d m sm]
    have : d+2 ≤ d^2 := by nlinarith
    omega
  suffices 0 < paramDim d (evenRanks d m) by
    rw [hardest] at this
    omega
  have a (i : Fin m) : 0 < evenRanks d m i :=
    Nat.lt_of_lt_of_le (Nat.div_pos big.le (NeZero.pos m)) (Nat.le_add_right _ _)
  rw [paramDim_eq_twice_cross _ (even_total d m)]
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  apply sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨i,mem_univ _,sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,?_⟩⟩
  rw [if_pos ne]
  exact Nat.mul_pos (a i) (a j)

theorem exact_impossible (hd : 2 ≤ d) (hm : 2 ≤ m) (D : ℕ) :
    ¬ Covers (simulable d m) D 0 := by
  rw [simulable,convexification]
  exact no_perfect d m (growing d m hd hm) D

def bits (x : ℝ) := Real.log x / Real.log 2

theorem memory_law :
    ∃ a b δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      let D := cost (simulable d m) δ
      1 ≤ D ∧ a ≤ bits D - exponent d m * bits (1/δ) ∧
        bits D - exponent d m * bits (1/δ) ≤ b := by
  obtain ⟨c,C,δ₀,hc,_,hδ,h1,h⟩ := menu_scaling d m
  refine ⟨bits c,bits C,δ₀,hδ,h1,?_⟩
  intro δ pos le
  let D := cost (simulable d m) δ
  obtain ⟨_,p,_,lo,hi⟩ := h δ pos le
  have pd : 0 < (D:ℝ) := Nat.cast_pos.mpr p
  have q : 0 < (D:ℝ)*δ^exponent d m := by positivity
  have e : bits D - exponent d m * bits (1/δ) = bits (D*δ^exponent d m) := by
    rw [bits,bits,bits, Real.log_mul pd.ne' (pow_ne_zero _ pos.ne'),Real.log_pow,
      one_div,Real.log_inv]
    ring
  refine ⟨p,?_⟩
  change bits c ≤ bits D - _ ∧ bits D - _ ≤ bits C
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hc lo) (Real.log_nonneg (by norm_num)),
    div_le_div_of_nonneg_right (Real.log_le_log q hi) (Real.log_nonneg (by norm_num))⟩

theorem six : exponent 6 2 = 9 ∧ exponent 6 3 = 12 ∧
    exponent 6 4 = 13 ∧ exponent 6 5 = 14 ∧ exponent 6 6 = 15 := by decide

end
end ProgMenu
