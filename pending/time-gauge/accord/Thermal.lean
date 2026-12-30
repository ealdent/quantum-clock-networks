import Accord
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp

/- **In thermal equilibrium there is no time.** The clocks may act on each other here in any way that lets their hands turn at one rate. If the whole is in thermal equilibrium, then the pairs of clocks do not agree, up to an amount that goes to zero with the number of clocks. -/
namespace Thermal
open scoped InnerProductSpace ComplexConjugate
open Accord ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {κ : Type*} [Fintype κ]

/-- The weight of a state with energy `e` at the inverse temperature `β`. -/
noncomputable def boltz (β e : ℝ) : ℝ := Real.exp (-(β * e))

omit [CompleteSpace V] in
/-- The hand takes the energy `ω` away. So it joins only states whose energies differ by `ω`. -/
theorem joins (b : OrthonormalBasis κ ℂ V) {E : κ → ℝ} {H M : V →L[ℂ] V} (hH : ∀ v w, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ) (hE : ∀ k, H (b k) = (E k : ℂ) • b k) {ω : ℝ}
    (hM : ∀ v, H (M v) = M (H v) - (ω : ℂ) • M v) (l k : κ) : E l = E k - ω ∨ ⟪b l, M (b k)⟫_ℂ = 0 := by
  have h1 : (E l : ℂ) * ⟪b l, M (b k)⟫_ℂ = ⟪b l, H (M (b k))⟫_ℂ := by
    rw [← hH, hE, inner_smul_left, Complex.conj_ofReal]
  rw [hM, hE, map_smul, inner_sub_right, inner_smul_right, inner_smul_right] at h1
  have h2 : ((E l : ℂ) - (E k - ω)) * ⟪b l, M (b k)⟫_ℂ = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left
    have : ((E l - (E k - ω) : ℝ) : ℂ) = 0 := by push_cast; exact h
    have := Complex.ofReal_eq_zero.mp this
    linarith
  · exact Or.inr h

/-- In equilibrium, taking the energy `ω` out and putting it in are related by a fixed factor. -/
theorem balance (b : OrthonormalBasis κ ℂ V) {E : κ → ℝ} {H M : V →L[ℂ] V} (hH : ∀ v w, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ) (hE : ∀ k, H (b k) = (E k : ℂ) • b k) {ω : ℝ}
    (hM : ∀ v, H (M v) = M (H v) - (ω : ℂ) • M v) (β : ℝ) : ∑ l, boltz β (E l) * ‖adjoint M (b l)‖ ^ 2 = Real.exp (β * ω) * ∑ k, boltz β (E k) * ‖M (b k)‖ ^ 2 := by
  have h1 : ∀ l, ‖adjoint M (b l)‖ ^ 2 = ∑ k, ‖⟪b l, M (b k)⟫_ℂ‖ ^ 2 := fun l => by
    rw [← b.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adjoint_inner_right, norm_inner_symm]
  have h2 : ∀ k, ‖M (b k)‖ ^ 2 = ∑ l, ‖⟪b l, M (b k)⟫_ℂ‖ ^ 2 := fun k => (b.sum_sq_norm_inner_right _).symm
  simp only [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rcases joins b hH hE hM l k with h | h
  · rw [h, boltz, boltz, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · simp [h]

/-- **In thermal equilibrium the pairs do not agree.** The average over the equilibrium state is at most `1 / (N (exp(β ω) - 1))`. -/
theorem none (b : OrthonormalBasis κ ℂ V) {ι : Type*} [Fintype ι] {a : ι → V →L[ℂ] V} (ha : ∀ i, ‖a i‖ ≤ 1) (hs : Separate a) {E : κ → ℝ} {H : V →L[ℂ] V}
    (hH : ∀ v w, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ) (hE : ∀ k, H (b k) = (E k : ℂ) • b k) {ω β : ℝ} (hM : ∀ i v, H (a i v) = a i (H v) - (ω : ℂ) • a i v) (hβ : 0 < β * ω) [Nonempty κ] :
    (∑ k, boltz β (E k) * accord a (b k)) / ∑ k, boltz β (E k) ≤ 1 / (Fintype.card ι * (Real.exp (β * ω) - 1)) := by
  have m : ∀ v, H (mean a v) = mean a (H v) - (ω : ℂ) • mean a v := fun v => by
    simp only [mean_apply, map_smul, map_sum, hM, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub]
    rw [smul_comm]
  have bal := balance b hH hE m β
  have c : ∑ l, boltz β (E l) * ‖adjoint (mean a) (b l)‖ ^ 2 ≤ ∑ l, boltz β (E l) * (‖mean a (b l)‖ ^ 2 + (Fintype.card ι : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := mean_calm a ha hs (b l)
    rwa [b.orthonormal.1 l, one_pow, mul_one] at this
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at c
  rw [bal] at c
  have Z : 0 < ∑ k, boltz β (E k) := Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty
  have g : 0 < Real.exp (β * ω) - 1 := by linarith [Real.add_one_lt_exp hβ.ne']
  simp only [← mean_sq]
  have d : (Real.exp (β * ω) - 1) * ∑ k, boltz β (E k) * ‖mean a (b k)‖ ^ 2 ≤ (∑ k, boltz β (E k)) * (Fintype.card ι : ℝ)⁻¹ := by linarith
  rw [div_le_iff₀ Z, one_div, mul_inv]
  calc _ = (Real.exp (β * ω) - 1)⁻¹ * ((Real.exp (β * ω) - 1) * ∑ k, boltz β (E k) * ‖mean a (b k)‖ ^ 2) := by field_simp
    _ ≤ (Real.exp (β * ω) - 1)⁻¹ * ((∑ k, boltz β (E k)) * (Fintype.card ι : ℝ)⁻¹) := by gcongr
    _ = _ := by ring

#print axioms joins
#print axioms balance
#print axioms none
end Thermal

#print axioms Thermal.joins
#print axioms Thermal.balance
#print axioms Thermal.none
