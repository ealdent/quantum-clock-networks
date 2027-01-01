import Askedlevels

/- **The part of a state outside finitely many levels is small if the levels are many.** The theorems for bodies with infinitely many levels (`Nostate.no_level_state`, `Levelstime.levels_time`) have an error: the part of the unchanging state in which the body is outside the chosen levels `S`. Here this part is as small as wanted for a large set `S` (`tail`, `outside_small`), under one condition on how the body lies in the larger thing: nothing is outside all levels (`whole`). That is, a state of the larger thing in which the body is in no level at all is zero.

The condition holds if the body is the whole thing (`whole_self`). It does not follow from `Onlyeven.Inside` alone. `Inside` allows a way of putting the quantities of the body into the larger thing that sends every quantity of finite rank to zero. Then the body is outside every finite set of levels with the chance one, in every state. So the condition has to be assumed. -/
namespace Outside
open scoped InnerProductSpace
open ContinuousLinearMap
open Waveclocks (Field beside beside_at)
open Friedmann (step step_at)
open Onlyeven (Inside inside_self)
open Ownsplit (step_star)
open Manylevels Nearlevels

section tail
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*} {u : ι → Q} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {F : (Q →L[ℂ] Q) → (V →L[ℂ] V)}

omit [CompleteSpace Q] in
/-- A set of levels keeps the states in one of its levels. -/
theorem keeps_level (hu : Orthonormal ℂ u) {S : Finset ι} {n : ι} (hn : n ∈ S) : within u S * step (u n) (u n) = step (u n) (u n) := ContinuousLinearMap.ext fun x => by
  rw [ContinuousLinearMap.mul_apply, step_at, map_smul, within_level hu hn]

/-- **If nothing is outside all levels, the part of a state outside the levels `S` is small for every large set `S`.** `F` puts the quantities of the body into something larger. `whole` says: a state in which the body is in none of its levels is zero. -/
theorem tail (hu : Orthonormal ℂ u) (hF : Inside F) (whole : ∀ x : V, (∀ n, F (step (u n) (u n)) x = 0) → x = 0) (x : V) {ε : ℝ} (e0 : 0 < ε) : ∃ S₀ : Finset ι, ∀ S, S₀ ⊆ S → ‖F (1 - within u S) x‖ < ε := by
  classical
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℂ V, K = Submodule.span ℂ {z | ∃ n z', z = F (step (u n) (u n)) z'} := ⟨_, rfl⟩
  have gen : ∀ n z', F (step (u n) (u n)) z' ∈ K := fun n z' => by rw [hK]; exact Submodule.subset_span ⟨n, z', rfl⟩
  -- nothing is orthogonal to all states in which the body is in one level
  have bot : Kᗮ = ⊥ := (Submodule.eq_bot_iff _).mpr fun y hy => whole y fun n => by
    have h := (Submodule.mem_orthogonal K y).mp hy _ (gen n (F (step (u n) (u n)) y))
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← adjoint_inner_left, ← hF.star, step_star]
    exact h
  have top : K.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr bot
  have xin : x ∈ closure (K : Set V) := by
    rw [← Submodule.topologicalClosure_coe, top]
    exact Set.mem_univ x
  obtain ⟨b, bK, xb⟩ := Metric.mem_closure_iff.mp xin ε e0
  -- each of these states lies within finitely many levels
  have kept : ∀ z ∈ K, ∃ S₀ : Finset ι, ∀ S, S₀ ⊆ S → F (within u S) z = z := fun z hz => by
    rw [hK] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, z', rfl⟩ := hz
      refine ⟨{n}, fun S hS => ?_⟩
      rw [← ContinuousLinearMap.mul_apply, ← hF.mul, keeps_level hu (hS (Finset.mem_singleton_self n))]
    | zero => exact ⟨∅, fun S _ => map_zero _⟩
    | add z z' _ _ h h' =>
      obtain ⟨S₁, h₁⟩ := h
      obtain ⟨S₂, h₂⟩ := h'
      exact ⟨S₁ ∪ S₂, fun S hS => by rw [map_add, h₁ S (Finset.union_subset_left hS), h₂ S (Finset.union_subset_right hS)]⟩
    | smul c z _ h =>
      obtain ⟨S₁, h₁⟩ := h
      exact ⟨S₁, fun S hS => by rw [map_smul, h₁ S hS]⟩
  obtain ⟨S₀, hS₀⟩ := kept b bK
  refine ⟨S₀, fun S hS => ?_⟩
  have sub : ∀ z : V, F (1 - within u S) z = z - F (within u S) z := fun z => by
    have : F (within u S) z + F (1 - within u S) z = z := by rw [← ContinuousLinearMap.add_apply, ← hF.add, add_sub_cancel, hF.one, ContinuousLinearMap.one_apply]
    exact eq_sub_of_add_eq' this
  have e : F (1 - within u S) x = F (1 - within u S) (x - b) := by rw [map_sub, sub b, hS₀ S hS, sub_self, sub_zero]
  rw [e]
  refine lt_of_le_of_lt (((F _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ((hF.small _).trans (without_small hu S)))) ?_
  rwa [dist_eq_norm] at xb

omit [CompleteSpace Q] in
/-- **If the body is the whole thing, nothing is outside all levels**, because the levels are a basis. -/
theorem whole_self (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) (x : Q) (h : ∀ n, step (u n) (u n) x = 0) : x = 0 := total x fun n => by
  have := h n
  rw [step_at, smul_eq_zero] at this
  exact this.resolve_right (hu.ne_zero n)

end tail

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*} {u : ι → Q} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)}

/-- **The same for a state of light and the larger thing.** If nothing in `W` is outside all levels of the body, then in every state `Φ` of light and `W` the part in which the body is outside the levels `S` is small for every large set `S`. This is the error term of `Nostate.no_level_state` and of `Levelstime.levels_time`. -/
theorem outside_small (hu : Orthonormal ℂ u) (hE : Inside E) (whole : ∀ x : W, (∀ n, E (step (u n) (u n)) x = 0) → x = 0) (Φ : Field κ W) {ε : ℝ} (e0 : 0 < ε) : ∃ S₀ : Finset ι, ∀ S, S₀ ⊆ S → ‖beside (κ := κ) (E (1 - within u S)) Φ‖ < ε :=
  tail hu (hE.next (κ := κ)) (fun Ψ h => Stored.same fun m => by
    have z : (0 : Field κ W) m = 0 := by
      have h := Stored.at_smul (0 : ℂ) (0 : Field κ W) m
      rwa [zero_smul, zero_smul] at h
    rw [z]
    exact whole (Ψ m) fun n => by rw [← beside_at, h n, z]) Φ e0

/-- **For a body with levels and the light alone**, the part of every state outside the levels `S` is small for every large set `S`. -/
theorem outside_alone (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) (Φ : Field κ Q) {ε : ℝ} (e0 : 0 < ε) : ∃ S₀ : Finset ι, ∀ S, S₀ ⊆ S → ‖beside (κ := κ) (1 - within u S) Φ‖ < ε :=
  outside_small (E := fun X => X) hu inside_self (whole_self hu total) Φ e0

#print axioms keeps_level
#print axioms tail
#print axioms whole_self
#print axioms outside_small
#print axioms outside_alone
end Outside
