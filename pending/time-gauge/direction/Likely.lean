import Mathlib.Analysis.InnerProductSpace.PiL2

/- **From where to where a movement can lead.** A law of motion turns different states into different states. Therefore it cannot squeeze many states into few. This page puts that into numbers. If one starts from any of `d` different states, the chance to end in a condition with only `e` states is at most `e / d` on average. This holds for the law run forwards and for the law run backwards. So a special condition, such as clocks that agree or records that are still blank, does not come about by itself. It has to be there from the beginning. -/
namespace Likely
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {J K : Type*} [Fintype J] [Fintype K]

/-- The chance to find the state `x` in the condition that the states `w` make up. -/
noncomputable def chance (w : K → V) (x : V) : ℝ := ∑ k, ‖⟪w k, x⟫_ℂ‖ ^ 2

/-- **No squeezing.** The movement `U` keeps different states different. The chances to get from the states `v` into the condition `w` add up to at most the number of states in `w`. -/
theorem squeeze (U : V →ₗᵢ[ℂ] V) {v : J → V} (hv : Orthonormal ℂ v) {w : K → V} (hw : Orthonormal ℂ w) : ∑ j, chance w (U (v j)) ≤ Fintype.card K := by
  have o : Orthonormal ℂ fun j => U (v j) := hv.comp_linearIsometry U
  calc _ = ∑ k, ∑ j, ‖⟪w k, U (v j)⟫_ℂ‖ ^ 2 := by simp only [chance]; exact Finset.sum_comm
    _ ≤ ∑ _k : K, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
      have h := o.sum_inner_products_le (w k) (s := Finset.univ)
      rw [hw.1 k, one_pow] at h
      exact (Finset.sum_congr rfl fun j _ => by rw [norm_inner_symm]).trans_le h
    _ = _ := by simp

/-- **On average the chance is at most the ratio of the numbers of states.** -/
theorem average [Nonempty J] (U : V →ₗᵢ[ℂ] V) {v : J → V} (hv : Orthonormal ℂ v) {w : K → V} (hw : Orthonormal ℂ w) : (∑ j, chance w (U (v j))) / Fintype.card J ≤ (Fintype.card K : ℝ) / Fintype.card J :=
  div_le_div_of_nonneg_right (squeeze U hv hw) (Nat.cast_nonneg _)

/-- **Forwards and backwards alike.** The same bound holds for the reversed law. -/
theorem both_ways [Nonempty J] (U : V ≃ₗᵢ[ℂ] V) {v : J → V} (hv : Orthonormal ℂ v) {w : K → V} (hw : Orthonormal ℂ w) :
    (∑ j, chance w (U (v j))) / Fintype.card J ≤ (Fintype.card K : ℝ) / Fintype.card J ∧ (∑ j, chance w (U.symm (v j))) / Fintype.card J ≤ (Fintype.card K : ℝ) / Fintype.card J :=
  ⟨average U.toLinearIsometry hv hw, average U.symm.toLinearIsometry hv hw⟩

/-- **Most starting states do not lead there.** Among the starting states, those that reach the condition with a chance of at least `c` are at most `e / c`. -/
theorem rare (U : V →ₗᵢ[ℂ] V) {v : J → V} (hv : Orthonormal ℂ v) {w : K → V} (hw : Orthonormal ℂ w) {c : ℝ} [DecidablePred fun j => c ≤ chance w (U (v j))] : ((Finset.univ.filter fun j => c ≤ chance w (U (v j))).card : ℝ) * c ≤ Fintype.card K := by
  calc _ = ∑ _j ∈ Finset.univ.filter fun j => c ≤ chance w (U (v j)), c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.univ.filter fun j => c ≤ chance w (U (v j)), chance w (U (v j)) := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
    _ ≤ ∑ j, chance w (U (v j)) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => Finset.sum_nonneg fun k _ => sq_nonneg _
    _ ≤ _ := squeeze U hv hw

/-- **Records do not vanish by themselves.** A register that is written has one of `d` contents. So `k` written registers have `d ^ k` contents, and `l` written registers have `d ^ l`. If one starts with any of the contents of `k` registers, the law leads back to only `l` written registers with a chance of at most `1 / d ^ (k - l)`. -/
theorem records {d k l : ℕ} (hd : 0 < d) (lk : l ≤ k) (U : V ≃ₗᵢ[ℂ] V) {v : (Fin k → Fin d) → V} (hv : Orthonormal ℂ v) {w : (Fin l → Fin d) → V} (hw : Orthonormal ℂ w) :
    (∑ j, chance w (U (v j))) / (d : ℝ) ^ k ≤ 1 / (d : ℝ) ^ (k - l) ∧ (∑ j, chance w (U.symm (v j))) / (d : ℝ) ^ k ≤ 1 / (d : ℝ) ^ (k - l) := by
  have : Nonempty (Fin k → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ((Fintype.card (Fin l → Fin d) : ℕ) : ℝ) / (Fintype.card (Fin k → Fin d) : ℕ) = 1 / (d : ℝ) ^ (k - l) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rw [div_eq_div_iff (pow_pos d0 _).ne' (pow_pos d0 _).ne', one_mul, ← pow_add, Nat.add_sub_cancel' lk]
  have c : ((Fintype.card (Fin k → Fin d) : ℕ) : ℝ) = (d : ℝ) ^ k := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  have h := both_ways U hv hw
  rwa [e, c] at h

#print axioms squeeze
#print axioms average
#print axioms both_ways
#print axioms rare
#print axioms records
end Likely
