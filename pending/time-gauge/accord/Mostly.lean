import Accord
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **Most states have no time.** The clocks may act on each other here, but each clock keeps its own energy. Gravity between clocks at rest is like this: the rates depend on the energies, and the energies stay. Take all states with one total energy, in any list of orthogonal states that spans them. On average over the list the pairs of `N` clocks agree with less than `1 / N`. So a time is not something that clocks have by themselves. -/
namespace Mostly
open scoped InnerProductSpace ComplexConjugate
open Accord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {S : Submodule ℂ V} {κ : Type*} [Fintype κ]

/-- A sum of this kind over an orthonormal basis does not depend on the basis. -/
theorem any_basis (A B : V →L[ℂ] V) (b c : OrthonormalBasis κ ℂ S) : ∑ k, ⟪A (b k : V), B (b k : V)⟫_ℂ = ∑ k, ⟪A (c k : V), B (c k : V)⟫_ℂ := by
  classical
  have e : ∀ k, (b k : V) = ∑ j, ⟪c j, b k⟫_ℂ • (c j : V) := fun k => by
    have := congrArg (fun x : S => (x : V)) (c.sum_repr' (b k)).symm
    simpa using this
  have t : ∀ k, ⟪A (b k : V), B (b k : V)⟫_ℂ = ∑ j, ∑ l, (⟪c l, b k⟫_ℂ * ⟪b k, c j⟫_ℂ) * ⟪A (c j : V), B (c l : V)⟫_ℂ := fun k => by
    conv_lhs => rw [e k]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_conj_symm, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.sum_congr rfl fun k _ => t k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have s : ∀ l, ∑ k, (⟪c l, b k⟫_ℂ * ⟪b k, c j⟫_ℂ) * ⟪A (c j : V), B (c l : V)⟫_ℂ = (if l = j then 1 else 0) * ⟪A (c j : V), B (c l : V)⟫_ℂ := fun l => by
    rw [← Finset.sum_mul, b.sum_inner_mul_inner, orthonormal_iff_ite.mp c.orthonormal]
  rw [Finset.sum_congr rfl fun l _ => s l]
  simp

/-- A movement that keeps the states of `S` and turns only the hand `A` removes the sum. -/
theorem removed {A B : V →L[ℂ] V} (U : V →ₗᵢ[ℂ] V) (hU : ∀ v ∈ S, U v ∈ S) {u : ℂ} (hu : u ≠ 1) (hA : ∀ v, A (U v) = u • U (A v)) (hB : ∀ v, B (U v) = U (B v)) (b : OrthonormalBasis κ ℂ S) :
    ∑ k, ⟪A (b k : V), B (b k : V)⟫_ℂ = 0 := by
  haveI : FiniteDimensional ℂ S := Module.Finite.of_basis b.toBasis
  let R : S →ₗᵢ[ℂ] S := ⟨(U.toLinearMap.restrict hU), fun v => U.norm_map v⟩
  let c : OrthonormalBasis κ ℂ S := b.map (R.toLinearIsometryEquiv rfl)
  have hc : ∀ k, (c k : V) = U (b k : V) := fun k => rfl
  have e := any_basis A B b c
  have t : ∀ k, ⟪A (c k : V), B (c k : V)⟫_ℂ = conj u * ⟪A (b k : V), B (b k : V)⟫_ℂ := fun k => by
    rw [hc, hA, hB, inner_smul_left, U.inner_map_map]
  rw [Finset.sum_congr rfl fun k _ => t k, ← Finset.mul_sum] at e
  have h : (1 - conj u) * ∑ k, ⟪A (b k : V), B (b k : V)⟫_ℂ = 0 := by linear_combination e
  refine (mul_eq_zero.mp h).resolve_left fun z => hu ?_
  have : conj u = 1 := (sub_eq_zero.mp z).symm
  simpa using congrArg conj this

variable {ι : Type*} [Fintype ι]

/-- Every clock has a movement of its own that turns its hand and no other hand, and that keeps the total energy. -/
def Keeps (S : Submodule ℂ V) (a : ι → V →L[ℂ] V) : Prop := ∀ i, ∃ (U : V →ₗᵢ[ℂ] V) (u : ℂ), u ≠ 1 ∧ (∀ v ∈ S, U v ∈ S) ∧ (∀ v, a i (U v) = u • U (a i v)) ∧ ∀ j, j ≠ i → ∀ v, a j (U v) = U (a j v)

/-- **On average over all states with the same energy, the pairs agree with at most `1 / N`.** -/
theorem average {a : ι → V →L[ℂ] V} (ha : ∀ i, ‖a i‖ ≤ 1) (h : Keeps S a) (b : OrthonormalBasis κ ℂ S) : ∑ k, accord a (b k : V) ≤ Fintype.card κ / Fintype.card ι := by
  classical
  have e : ∑ k, accord a (b k : V) = (∑ i, ∑ j, (∑ k, ⟪a i (b k : V), a j (b k : V)⟫_ℂ).re) / (Fintype.card ι : ℝ) ^ 2 := by
    simp only [accord, ← Finset.sum_div, Complex.re_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have z : ∀ i, ∑ j, (∑ k, ⟪a i (b k : V), a j (b k : V)⟫_ℂ).re ≤ Fintype.card κ := fun i => by
    rw [Finset.sum_eq_single i]
    · rw [Complex.re_sum]
      have : ∀ k ∈ Finset.univ, (⟪a i (b k : V), a i (b k : V)⟫_ℂ).re ≤ 1 := fun k _ => by
        have n : ‖(b k : V)‖ = 1 := b.orthonormal.1 k
        have l := (a i).le_of_opNorm_le (ha i) (b k : V)
        rw [n, mul_one] at l
        rw [show (⟪a i (b k : V), a i (b k : V)⟫_ℂ).re = ‖a i (b k : V)‖ ^ 2 from @inner_self_eq_norm_sq ℂ V _ _ _ _]
        exact pow_le_one₀ (norm_nonneg _) l
      simpa using Finset.sum_le_sum this
    · intro j _ hj
      obtain ⟨U, u, hu, hS, hi, ho⟩ := h i
      rw [removed U hS hu hi (ho j hj) b, Complex.zero_re]
    · exact fun k => absurd (Finset.mem_univ i) k
  rw [e]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with n | n
  · simp [n]
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast n
  rw [div_le_div_iff₀ (by positivity) p]
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => z i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith

/-- **Most states have no time.** In every list of orthogonal states that spans the states with one energy, the share of those whose pairs agree with at least `ε` is at most `1 / (ε N)`. -/
theorem mostly {a : ι → V →L[ℂ] V} (ha : ∀ i, ‖a i‖ ≤ 1) (h : Keeps S a) (b : OrthonormalBasis κ ℂ S) (ε : ℝ) [DecidablePred fun k => ε ≤ accord a (b k : V)] :
    (Finset.univ.filter fun k => ε ≤ accord a (b k : V)).card * ε ≤ Fintype.card κ / Fintype.card ι := by
  calc _ = ∑ _k ∈ Finset.univ.filter (fun k => ε ≤ accord a (b k : V)), ε := by simp
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k => ε ≤ accord a (b k : V)), accord a (b k : V) := Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2
    _ ≤ ∑ k, accord a (b k : V) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => accord_nonneg a _
    _ ≤ _ := average ha h b

#print axioms any_basis
#print axioms removed
#print axioms average
#print axioms mostly
end Mostly

#print axioms Mostly.any_basis
#print axioms Mostly.removed
#print axioms Mostly.average
#print axioms Mostly.mostly
