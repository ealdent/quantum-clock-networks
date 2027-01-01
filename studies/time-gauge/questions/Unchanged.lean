import Always
import Stepwise

/- What if only the unchanged states of the universe have a meaning? And what if the state of the universe is only nearly unchanged? -/
namespace Unchanged
open Carried Lawful Averaged Always NormedSpace
open scoped InnerProductSpace

variable {J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {E : ℝ → J →ₗ[ℂ] J} {V : ℝ → J →ₗᵢ[ℂ] J} {c : S →ₗᵢ[ℂ] J}

/-- An unchanged state of the universe shows the state `V t (c u)` at the reading `t` if the rest is in the state `u` at the reading `0`. Let `W` be any change of description among unchanged states that keeps
    all products of two readings. Nothing else is asked of `W`, not even that it is linear. Then `W` commutes with the energy of the rest. -/
theorem energy_kept {K : S → J} (hK : ∀ u, HasDerivAt (fun t => V t (c u)) (K u) 0) (none : ∀ x, V 0 x = x) {h : S →L[ℂ] S} (mean : ∀ u v, ⟪c u, K v⟫_ℂ = ⟪u, h v⟫_ℂ) {W : S → S} (onto : Function.Surjective W)
    (keep : ∀ s t u v, ⟪V s (c (W u)), V t (c (W v))⟫_ℂ = ⟪V s (c u), V t (c v)⟫_ℂ) (v : S) : h (W v) = W (h v) := by
  have k₀ : ∀ u v, ⟪W u, W v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by simpa only [none, LinearIsometry.inner_map_map] using keep 0 0 u v
  have k₁ : ∀ u v, ⟪W u, h (W v)⟫_ℂ = ⟪u, h v⟫_ℂ := fun u v => by
    have a : ∀ u v, HasDerivAt (fun t => ⟪V 0 (c u), V t (c v)⟫_ℂ) ⟪u, h v⟫_ℂ 0 := fun u v => by
      have := (hasDerivAt_const (0 : ℝ) (V 0 (c u))).inner ℂ (hK v)
      rw [inner_zero_left, add_zero, none, mean] at this
      simpa only [none] using this
    have b := a (W u) (W v)
    simp only [keep] at b
    exact b.unique (a u v)
  refine ext_inner_left ℂ fun x => ?_
  obtain ⟨u, rfl⟩ := onto x
  rw [k₁, k₀]

/-- **The history is a fact about the unchanged states alone.** Let the history of the rest start at `u`. In the other description it starts at `W u`, and it is the same history, changed by `W` at every reading.
    The energy, and with it Schrödinger's equation, is the same in both descriptions. -/
theorem history_kept [CompleteSpace S] {K : S → J} (hK : ∀ u, HasDerivAt (fun t => V t (c u)) (K u) 0) (none : ∀ x, V 0 x = x) {h : S →L[ℂ] S} (mean : ∀ u v, ⟪c u, K v⟫_ℂ = ⟪u, h v⟫_ℂ) {W : S → S}
    (onto : Function.Surjective W) (keep : ∀ s t u v, ⟪V s (c (W u)), V t (c (W v))⟫_ℂ = ⟪V s (c u), V t (c v)⟫_ℂ) (u : S) (t : ℝ) : exp ℝ (t • h) (W u) = W (exp ℝ (t • h) u) := by
  have k₀ : ∀ u v, ⟪W u, W v⟫_ℂ = ⟪u, v⟫_ℂ := fun u v => by simpa only [none, LinearIsometry.inner_map_map] using keep 0 0 u v
  have com := energy_kept hK none mean onto keep
  -- A map that keeps all products and reaches every state is linear.
  have add : ∀ u v, W (u + v) = W u + W v := fun u v => ext_inner_left ℂ fun x => by
    obtain ⟨y, rfl⟩ := onto x; rw [inner_add_right, k₀, k₀, k₀, inner_add_right]
  have smul : ∀ (z : ℂ) u, W (z • u) = z • W u := fun z u => ext_inner_left ℂ fun x => by
    obtain ⟨y, rfl⟩ := onto x; rw [inner_smul_right, k₀, k₀, inner_smul_right]
  let L : S →ₗᵢ[ℂ] S := ⟨⟨⟨W, add⟩, smul⟩, fun u => by
    show ‖W u‖ = ‖u‖
    rw [@norm_eq_sqrt_re_inner ℂ, k₀, ← @norm_eq_sqrt_re_inner ℂ]⟩
  have c : Commute L.toContinuousLinearMap (t • h) := (show Commute L.toContinuousLinearMap h from ContinuousLinearMap.ext fun v => (com v).symm).smul_right t
  have := c.exp_right ℝ
  exact (DFunLike.congr_fun this u).symm

/-- **A state that is only nearly unchanged.** Let the symmetry move the state `Ψ` of the universe by at most `ε t` in the time `t`. Then the history of the rest differs from a history that obeys the law by at
    most `ε t`. -/
theorem nearly {D : Set S} {K : S → J} {h : S → S} {w : ℝ → S →ₗᵢ[ℂ] S} (q : Asks E) (m : Moves E V) (e : Energy E V c D K h w) {Ψ : J} {ε : ℝ} (near : ∀ t, ‖V t Ψ - Ψ‖ ≤ ε * |t|) :
    ∃ u, c u = E 0 Ψ ∧ ∀ t, ‖E t Ψ - (V t).comp (c.comp (w (-t))) (w t u)‖ ≤ ε * |t| := by
  obtain ⟨u, hu⟩ := e.onto (E 0 Ψ) (q.twice 0 Ψ)
  refine ⟨u, hu, fun t => ?_⟩
  have s := m.shift t 0 Ψ
  rw [zero_add] at s
  have : (V t).comp (c.comp (w (-t))) (w t u) = E t (V t Ψ) := by
    simp only [LinearIsometry.coe_comp, Function.comp_apply]
    rw [← e.add, neg_add_cancel, e.none, hu, s]
  rw [this, ← map_sub]
  refine (Stepwise.short q _ _).trans ?_
  rw [norm_sub_rev]; exact near t

#print axioms energy_kept
#print axioms history_kept
#print axioms nearly
end Unchanged
