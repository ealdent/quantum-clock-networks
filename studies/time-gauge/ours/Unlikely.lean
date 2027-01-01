import Retold
import Mostly
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- **In most divisions of the same universe there is no time.** One universe is fixed, with its energy and its state. It is divided into clocks in one way, and each clock keeps its own energy. Now take the other divisions: every change of description that keeps the states of this total energy gives one. Average over all of them, in any way in which no change of description is preferred. Then the pairs of clocks agree with at most `1 / N` on average, and at most a share `1 / (ε N)` of the divisions has clocks that agree with `ε` or more. -/
namespace Unlikely
open scoped InnerProductSpace ComplexConjugate
open Accord OneTime Mostly Retold MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {S : Submodule ℂ V} {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]

/-- **A change of description leads from any state of length one to any other with the same energy.** -/
theorem reach {go : ℝ → V →ₗᵢ[ℂ] V} {Ψ Φ : V} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (same : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ ∧ go t Φ = p • Φ) :
    ∃ W : V ≃ₗᵢ[ℂ] V, (∀ t v, W (go t v) = go t (W v)) ∧ W Φ = Ψ := by
  refine ⟨carry Φ Ψ hΦ hΨ, fun t v => ?_, step_takes hΦ hΨ⟩
  obtain ⟨p, h1, h2⟩ := same t
  have p1 : ‖p‖ = 1 := by
    have := (go t).norm_map Ψ
    rwa [h1, norm_smul, hΨ, mul_one] at this
  exact step_law p1 h2 h1 v

/-- Changes of description that take the states of a basis to `Ψ`, one after the other, followed by any fixed one, give divisions in which the pairs agree with at most `1 / N` on average. -/
theorem turns {a : ι → V →L[ℂ] V} (ha : ∀ i, ‖a i‖ ≤ 1) (h : Keeps S a) (b : OrthonormalBasis κ ℂ S) {Ψ : V} (g : κ → V ≃ₗᵢ[ℂ] V) (hg : ∀ k, g k (b k) = Ψ)
    (W : V ≃ₗᵢ[ℂ] V) (hW : ∀ v, W v ∈ S ↔ v ∈ S) : ∑ k, accord (moved (W.trans (g k)) a) Ψ ≤ Fintype.card κ / Fintype.card ι := by
  haveI : FiniteDimensional ℂ S := Module.Finite.of_basis b.toBasis
  have hs : ∀ v ∈ S, W.symm v ∈ S := fun v hv => (hW _).mp (by rwa [W.apply_symm_apply])
  let R : S →ₗᵢ[ℂ] S := ⟨(W.symm.toLinearEquiv.toLinearMap.restrict hs), fun v => W.symm.norm_map v⟩
  let c : OrthonormalBasis κ ℂ S := b.map (R.toLinearIsometryEquiv rfl)
  have hc : ∀ k, (c k : V) = W.symm (b k : V) := fun k => rfl
  have e : ∀ k, accord (moved (W.trans (g k)) a) Ψ = accord a (c k : V) := fun k => by
    rw [moved_accord, hc, ← hg k]
    congr 1
    show W.symm ((g k).symm (g k (b k : V))) = _
    rw [(g k).symm_apply_apply]
  rw [Finset.sum_congr rfl fun k _ => e k]
  exact average ha h c

section average
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **On average over the divisions, the pairs agree with at most `1 / N`.** `G` is a group of changes of description that keep the states with the given energy, and it contains enough of them to reach `Ψ` from every state of one basis. `μ` is any average over `G` in which no change of description is preferred. -/
theorem usual {a : ι → V →L[ℂ] V} (ha : ∀ i, ‖a i‖ ≤ 1) (h : Keeps S a) (b : OrthonormalBasis κ ℂ S) [Nonempty κ] {Ψ : V} (hΨ : ‖Ψ‖ = 1) (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (hρ : ∀ g v, ρ g v ∈ S ↔ v ∈ S)
    (enough : ∀ k, ∃ g, ρ g (b k) = Ψ) (meas : Measurable fun g => accord (moved (ρ g) a) Ψ) : ∫ g, accord (moved (ρ g) a) Ψ ∂μ ≤ 1 / Fintype.card ι := by
  choose g hg using enough
  have small : ∀ W : V ≃ₗᵢ[ℂ] V, accord (moved W a) Ψ ≤ 1 := fun W => by
    rw [moved_accord]
    exact accord_le a ha (by rw [W.symm.norm_map, hΨ])
  have int : ∀ k, Integrable (fun x => accord (moved (ρ (g k * x)) a) Ψ) μ := fun k =>
    Integrable.of_bound ((meas.comp (measurable_const_mul (g k))).aestronglyMeasurable) 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (accord_nonneg _ _)]
      exact small _)
  have e : ∀ k, ∫ x, accord (moved (ρ (g k * x)) a) Ψ ∂μ = ∫ x, accord (moved (ρ x) a) Ψ ∂μ := fun k => integral_mul_left_eq_self (fun x => accord (moved (ρ x) a) Ψ) (g k)
  have s : (Fintype.card κ : ℝ) * ∫ x, accord (moved (ρ x) a) Ψ ∂μ ≤ Fintype.card κ / Fintype.card ι := by
    calc _ = ∑ k, ∫ x, accord (moved (ρ (g k * x)) a) Ψ ∂μ := by rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∫ x, ∑ k, accord (moved (ρ (g k * x)) a) Ψ ∂μ := (integral_finset_sum _ fun k _ => int k).symm
      _ ≤ ∫ _x, (Fintype.card κ / Fintype.card ι : ℝ) ∂μ := by
        refine integral_mono (integrable_finset_sum _ fun k _ => int k) (integrable_const _) fun x => ?_
        have := turns ha h b (fun k => ρ (g k)) hg (ρ x) (hρ x)
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
        rw [map_mul]
        rfl
      _ = _ := by simp
  have p : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rw [div_eq_mul_one_div] at s
  exact le_of_mul_le_mul_left s p

/-- **In most divisions there is no time.** The share of the divisions in which the pairs of clocks agree with at least `ε` is at most `1 / (ε N)`. -/
theorem unlikely {a : ι → V →L[ℂ] V} (ha : ∀ i, ‖a i‖ ≤ 1) (h : Keeps S a) (b : OrthonormalBasis κ ℂ S) [Nonempty κ] {Ψ : V} (hΨ : ‖Ψ‖ = 1) (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (hρ : ∀ g v, ρ g v ∈ S ↔ v ∈ S)
    (enough : ∀ k, ∃ g, ρ g (b k) = Ψ) (meas : Measurable fun g => accord (moved (ρ g) a) Ψ) {ε : ℝ} (hε : 0 < ε) : μ.real {g | ε ≤ accord (moved (ρ g) a) Ψ} ≤ 1 / (ε * Fintype.card ι) := by
  have small : ∀ W : V ≃ₗᵢ[ℂ] V, accord (moved W a) Ψ ≤ 1 := fun W => by
    rw [moved_accord]
    exact accord_le a ha (by rw [W.symm.norm_map, hΨ])
  have int : Integrable (fun x => accord (moved (ρ x) a) Ψ) μ :=
    Integrable.of_bound meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (accord_nonneg _ _)]
      exact small _)
  have m := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun x => accord_nonneg (moved (ρ x) a) Ψ) int ε
  have u := usual (μ := μ) ha h b hΨ ρ hρ enough meas
  rw [← div_div, div_right_comm, le_div_iff₀ hε, mul_comm]
  exact m.trans u
end average

#print axioms reach
#print axioms turns
#print axioms usual
#print axioms unlikely
end Unlikely
