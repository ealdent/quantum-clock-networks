import Everystate

/- **Which matter is never left alone by light?** `Everystate.Bright` asks that no light of one frequency leaves a state of the matter alone. Here is a condition that can be read off from the levels: all levels have different energies, and from each level the light leads to another one (`every_level`). For two equal atoms this can fail: the state of both that changes its sign if the atoms are exchanged is left alone by light that acts on both in the same way. -/
namespace Everylevel
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Everystate Pushed

variable {κ : Type*} {f : κ → ℝ} {s : Finset κ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {n : Type*} [Fintype n]

omit [CompleteSpace Q] in
/-- If all levels have different energies, a state that the energy only multiplies by a number is one of the levels. -/
theorem is_level (b : OrthonormalBasis n ℂ Q) {h : Q →L[ℂ] Q} {e : n → ℂ} (levels : ∀ i, h (b i) = e i • b i) (apart : ∀ i j, e i = e j → i = j) {q : Q} (one : ‖q‖ = 1) {z : ℂ} (hz : h q = z • q) : ∃ i, ∃ c : ℂ, c ≠ 0 ∧ q = c • b i := by
  have each : ∀ i, ⟪b i, q⟫_ℂ ≠ 0 → e i = z := fun i no => by
    have l : ⟪b i, h q⟫_ℂ = e i * ⟪b i, q⟫_ℂ := by
      conv_lhs => rw [← b.sum_repr' q, map_sum, inner_sum]
      rw [Finset.sum_eq_single i]
      · rw [map_smul, levels, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
        norm_num
        ring
      · exact fun j _ ne => by rw [map_smul, levels, inner_smul_right, inner_smul_right, b.orthonormal.2 (Ne.symm ne), mul_zero, mul_zero]
      · exact fun no => absurd (Finset.mem_univ i) no
    rw [hz, inner_smul_right] at l
    exact (mul_right_cancel₀ no l).symm
  obtain ⟨i, hi⟩ : ∃ i, ⟪b i, q⟫_ℂ ≠ 0 := by
    by_contra none
    push_neg at none
    have : q = 0 := by rw [← b.sum_repr' q]; exact Finset.sum_eq_zero fun i _ => by rw [none i, zero_smul]
    rw [this, norm_zero] at one
    exact zero_ne_one one
  refine ⟨i, ⟪b i, q⟫_ℂ, hi, ?_⟩
  conv_lhs => rw [← b.sum_repr' q]
  exact Finset.sum_eq_single i (fun j _ ne => by
    by_contra no
    have : ⟪b j, q⟫_ℂ ≠ 0 := fun h0 => no (by rw [h0, zero_smul])
    exact ne (apart j i ((each j this).trans (each i hi).symm))) (fun no => absurd (Finset.mem_univ i) no)

/-- **Matter is never left alone by the light of the wave `i`**, if all its levels have different energies and the light leads from each level to another one, by taking a quantum or by giving one. No other wave has the same frequency here. -/
theorem every_level (b : OrthonormalBasis n ℂ Q) {h : Q →L[ℂ] Q} {e : n → ℂ} (levels : ∀ i, h (b i) = e i • b i) (apart : ∀ i j, e i = e j → i = j) {a : κ → Q →L[ℂ] Q} {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) (leads : ∀ l, ∃ m, m ≠ l ∧ (⟪b m, a i (b l)⟫_ℂ ≠ 0 ∨ ⟪b m, adjoint (a i) (b l)⟫_ℂ ≠ 0)) : Bright h a s f (f i) :=
  bright_one hi single fun q one ⟨_, e1⟩ ⟨_, e2⟩ ⟨_, e3⟩ => by
    obtain ⟨l, c, c0, rfl⟩ := is_level b levels apart one e1
    obtain ⟨m, ne, there⟩ := leads l
    have k := congrArg (fun v => ⟪b m, v⟫_ℂ) e2
    have k' := congrArg (fun v => ⟪b m, v⟫_ℂ) e3
    simp only [map_smul, inner_smul_right, b.orthonormal.2 ne, mul_zero] at k k'
    exact there.elim (fun h => h ((mul_eq_zero.mp k).resolve_left c0)) fun h => h ((mul_eq_zero.mp k').resolve_left c0)

#print axioms is_level
#print axioms every_level
end Everylevel
