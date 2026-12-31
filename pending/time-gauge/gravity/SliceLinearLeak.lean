import SliceLinearLeakOverlap
import SliceAccuracyVarianceBase

/-! # Linear leakage bounds for an arbitrary normalized finite measurement

Write X, Y for distinct outcomes and N for the number of outcomes.
The hypothesis is a uniform bound δ on the quadratic forms of X Y X
at unit inputs. Positivity of the middle outcome gives the same bound
on the norm of X Y Z whenever Y differs from X and Z. Then use

    XY = (1-X) X Y + X Y (1-Y) - X (1-X-Y) Y.

Expansion by normalization gives N-1, N-1 and N-2 admissible terms,
so the product is bounded in norm by (3N-4) δ. No assumption of
commutativity or proximity to a projection enters the estimate.
The uniform scalar measurement forces any such coefficient to be at
least N. In particular the two-outcome coefficient is exact.
-/
noncomputable section
namespace ADM.Slice.Accuracy.Device
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι]

theorem linear_leak_vectors (D : Device ι) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i j, i ≠ j → ∀ x,
      (⟪D.effect i x,D.effect j (D.effect i x)⟫_ℂ).re ≤ δ * ‖x‖^2)
    (i j : ι) (hne : i ≠ j) :
    ‖D.effect i * D.effect j‖ ≤ (3 * (Fintype.card ι : ℝ) - 4) * δ := by
  refine D.linear_leak_of_unit hd ?_ i j hne
  intro a b hab x hx
  have he : ⟪D.effect a x,D.effect b (D.effect a x)⟫_ℂ =
      ⟪x,(D.effect a * D.effect b * D.effect a) x⟫_ℂ :=
    (D.self a).isSymmetric _ _
  have hh := h a b hab x
  rwa [he,hx,one_pow,mul_one] at hh

/-- The estimate in the other direction is contractivity of a single effect. -/
theorem compression_le (D : Device ι) (i j : ι) :
    ‖D.effect i * D.effect j * D.effect i‖ ≤ ‖D.effect i * D.effect j‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (effect_norm D.self D.pos D.total i))

/-- On a complex line the uniform measurement has product norm 1/N²
and compression norm 1/N³ for every ordered pair. -/
theorem uniform_example (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ D : Device ι, (∀ i j, ‖D.effect i * D.effect j‖ = ((Fintype.card ι : ℝ)⁻¹)^2) ∧
      ∀ i j, ‖D.effect i * D.effect j * D.effect i‖ = ((Fintype.card ι : ℝ)⁻¹)^3 := by
  let a := (Fintype.card ι : ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  let P : ι → Op ℂ := fun _ => (a : ℂ) • (1 : Op ℂ)
  have hs (i : ι) : IsSelfAdjoint (P i) := by
    unfold P
    rw [IsSelfAdjoint,star_smul,Complex.star_def,Complex.conj_ofReal,star_one]
  have hp (i : ι) (x : ℂ) : 0 ≤ (⟪x,P i x⟫_ℂ).re := by
    unfold P
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      inner_smul_right,Complex.re_ofReal_mul]
    have he : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜:=ℂ) x
    rw [he]
    exact mul_nonneg ha (sq_nonneg _)
  have ht : ∑ i, P i = 1 := by
    have hr : (Fintype.card ι : ℝ) * a = 1 :=
      mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
    have hw : ∑ _ : ι, a = 1 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hr]
    unfold P
    rw [← Finset.sum_smul,← Complex.ofReal_sum,hw,Complex.ofReal_one,one_smul]
  refine ⟨⟨ℂ,P,hs,hp,ht⟩,?_,?_⟩
  · intro i j
    change ‖P i * P j‖ = a^2
    simp only [P,smul_mul_assoc,one_mul,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg ha,norm_one,mul_one,pow_two]
  · intro i j
    change ‖P i * P j * P i‖ = a^3
    simp only [P,smul_mul_assoc,one_mul,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg ha,norm_one,mul_one]
    ring

/-- Every universal coefficient in a linear estimate must grow at
least proportionally to the number of outcomes. -/
theorem linear_necessary (i j : ι) (hne : i ≠ j) {C : ℝ}
    (h : ∀ (D : Device ι) {δ : ℝ}, 0 ≤ δ →
      (∀ a b, a ≠ b → ‖D.effect a * D.effect b * D.effect a‖ ≤ δ) →
        ∀ a b, a ≠ b → ‖D.effect a * D.effect b‖ ≤ C * δ) :
    (Fintype.card ι : ℝ) ≤ C := by
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨D,h₂,h₃⟩ := uniform_example ι
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := h D (δ := ((Fintype.card ι : ℝ)⁻¹)^3) (by positivity)
    (fun a b _ => (h₃ a b).le) i j hne
  rw [h₂] at hh
  apply le_of_mul_le_mul_right _ (show 0 < ((Fintype.card ι : ℝ)⁻¹)^3 by positivity)
  rwa [pow_succ _ 2,← mul_assoc,mul_comm (Fintype.card ι : ℝ),
    mul_assoc,mul_inv_cancel₀ hn.ne',mul_one]

#print axioms linear_leak_vectors
#print axioms compression_le
#print axioms uniform_example
#print axioms linear_necessary
end ADM.Slice.Accuracy.Device
