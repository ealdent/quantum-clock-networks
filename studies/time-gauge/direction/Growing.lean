import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **A quantity that always grows.** The simplest idea of a direction of time is a quantity that never decreases, whatever the state is. This page says when there is one. Such a quantity is the same thing as a clock whose readings never go back. In a universe with finitely many states there is none, except quantities that do not change at all. -/
namespace Growing
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- What the quantity `M` shows on average in the state `v`. -/
noncomputable def shows (M : V →L[ℂ] V) (v : V) : ℝ := (⟪v, M v⟫_ℂ).re

/-- The movement `go` never lowers what `M` shows, in no state. -/
def Grows (go : ℝ → V → V) (M : V →L[ℂ] V) : Prop := ∀ s t, s ≤ t → ∀ v, shows M (go s v) ≤ shows M (go t v)

/-- The chance that a clock reads a time between `s` and `t`. -/
noncomputable def read (go : ℝ → V → V) (M : V →L[ℂ] V) (s t : ℝ) (v : V) : ℝ := shows M (go t v) - shows M (go s v)

/-- **A quantity that always grows is a clock.** Let `M` lie between zero and one. Then what it gains between `s` and `t` is a probability. The probabilities of neighbouring stretches of time add up, all together are at most one, and they move along with the state. So they are the readings of a clock that never goes back. -/
theorem clock {go : ℝ → V → V} (group : ∀ s t v, go (s + t) v = go s (go t v)) (norm : ∀ t v, ‖go t v‖ = ‖v‖) {M : V →L[ℂ] V} (low : ∀ v, 0 ≤ shows M v) (high : ∀ v, shows M v ≤ ‖v‖ ^ 2) (grows : Grows go M) :
    (∀ s t v, s ≤ t → 0 ≤ read go M s t v) ∧ (∀ r s t v, read go M r s v + read go M s t v = read go M r t v) ∧ (∀ s t v, read go M s t v ≤ ‖v‖ ^ 2) ∧ ∀ r s t v, read go M s t (go r v) = read go M (s + r) (t + r) v := by
  refine ⟨fun s t v h => sub_nonneg.mpr (grows s t h v), fun r s t v => by simp only [read]; ring, fun s t v => ?_, fun r s t v => by simp only [read, group]⟩
  have h1 := high (go t v)
  rw [norm] at h1
  have h2 := low (go s v)
  simp only [read]
  linarith

/-- **And the other way round.** If the gains of `M` are never negative, `M` always grows. -/
theorem always {go : ℝ → V → V} {M : V →L[ℂ] V} (h : ∀ s t v, s ≤ t → 0 ≤ read go M s t v) : Grows go M := fun s t hst v => sub_nonneg.mp (h s t v hst)

/-- **In a state without change nothing grows.** -/
theorem still {go : ℝ → V → V} {Ψ : V} (rest : ∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ go t Ψ = p • Ψ) (M : V →L[ℂ] V) (s t : ℝ) : read go M s t Ψ = 0 := by
  have h : ∀ t, shows M (go t Ψ) = shows M Ψ := fun t => by
    obtain ⟨p, p1, hp⟩ := rest t
    have : (starRingEnd ℂ) p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, p1]; simp
    rw [shows, hp, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, this, one_mul, shows]
  rw [read, h, h, sub_self]

/-- The sum of `⟪b k, M (b k)⟫` over a complete list of different states does not depend on the list. -/
theorem any_list {κ : Type*} [Fintype κ] (b c : OrthonormalBasis κ ℂ V) (M : V →L[ℂ] V) : ∑ k, ⟪b k, M (b k)⟫_ℂ = ∑ k, ⟪c k, M (c k)⟫_ℂ := by
  have : FiniteDimensional ℂ V := Module.Finite.of_basis b.toBasis
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  calc _ = ∑ k, ∑ j, ⟪b k, c j⟫_ℂ * ⟪c j, M (b k)⟫_ℂ := Finset.sum_congr rfl fun k _ => (c.sum_inner_mul_inner _ _).symm
    _ = ∑ j, ∑ k, ⟪M.adjoint (c j), b k⟫_ℂ * ⟪b k, c j⟫_ℂ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [M.adjoint_inner_left, mul_comm]
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [b.sum_inner_mul_inner, M.adjoint_inner_left]

/-- **Gains and losses cancel.** In a universe with finitely many states, take any quantity and one step of the movement. Over any complete list of different states, the quantity gains as much as it loses. So for states in which something grows there are states in which it shrinks as much. -/
theorem balance {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ V) (U : V ≃ₗᵢ[ℂ] V) (M : V →L[ℂ] V) : ∑ k, (shows M (U (b k)) - shows M (b k)) = 0 := by
  have e := any_list (b.map U) b M
  simp only [OrthonormalBasis.map_apply] at e
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simpa [shows] using congrArg Complex.re e

/-- **No quantity always grows in a universe with finitely many states.** If a step of the movement lowers `M` in no state, then it changes `M` in no state. -/
theorem finite [FiniteDimensional ℂ V] (U : V ≃ₗᵢ[ℂ] V) (M : V →L[ℂ] V) (h : ∀ v, shows M v ≤ shows M (U v)) (v : V) : shows M (U v) = shows M v := by
  by_cases v0 : v = 0
  · simp [v0]
  set w : V := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hw
  have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have w1 : ‖w‖ = 1 := by rw [hw, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have o : Orthonormal ℂ (fun x : ({w} : Set V) => (x : V)) := by
    constructor
    · rintro ⟨x, hx⟩
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact w1
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact absurd (Subtype.ext ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)) hxy
  obtain ⟨u, b, hu, hb⟩ := o.exists_orthonormalBasis_extension
  have mem : w ∈ u := hu (Set.mem_singleton w)
  have z := balance b U M
  have each := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (h (b k)))).mp z ⟨w, mem⟩ (Finset.mem_univ _)
  rw [hb] at each
  have e : shows M (U w) = shows M w := sub_eq_zero.mp each
  have s : ∀ x : V, shows M (((‖v‖⁻¹ : ℝ) : ℂ) • x) = ‖v‖⁻¹ ^ 2 * shows M x := fun x => by
    rw [shows, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, shows, pow_two]
  rw [hw, map_smul, s, s] at e
  exact mul_left_cancel₀ (pow_ne_zero 2 (inv_ne_zero n0)) e

#print axioms clock
#print axioms always
#print axioms still
#print axioms any_list
#print axioms balance
#print axioms finite
end Growing
