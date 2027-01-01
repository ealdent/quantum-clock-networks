import Nostate

/- **An example: a body with infinitely many levels and unbounded energy.** The body is the space of square-summable sequences. Its levels are the sequences with one entry (`level`). The level `n` has the energy `e n`, and the energies can be any real numbers, for example `n ^ 2` as for a particle in a box (`box_unbounded`). When a quantum is taken out of the wave `k`, the body goes one level up, with the strength `d k` (`up`). This interaction is bounded although the energy is not. The levels are orthonormal and total (`levels_orthonormal`, `levels_total`), the body alone turns each level at its energy (`alone_turns`), and no light leaves a state of the body alone (`wakes`), for every finite set of levels. So `Nostate.no_level_state` holds for this body (`box_no_state`).

Two general facts are also here. A law that turns each level of a total set at its energy is continuous in the time (`turns_cont`). And a body is a part of itself (`free_self`, `feels_self`), so the whole in the theorem can be the body alone with the light. -/
namespace Boxatom
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime (turn turn_norm)
open Anyroom (turn_moves)
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Truelight (glow)
open Bodylight (intensity)
open Stored Standstill Onlyeven Samepitch Bodylaw Notalone Manylevels Leastlevels Nostate

section general
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*} {u : ι → Q} {e : ι → ℝ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q}

/-- **A law that turns each level at its energy is continuous in the time**, if the levels are total. The energies need not be bounded. -/
theorem turns_cont (hu : Orthonormal ℂ u) (total : ∀ x : Q, (∀ n, ⟪u n, x⟫_ℂ = 0) → x = 0) (h : Turns u e P) (v : Q) : Continuous fun t => P t v := by
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, ε0, hε⟩ := Metric.mem_uniformity_dist.mp hU
  obtain ⟨F, hF⟩ := fills hu total v ε0
  refine ⟨fun t => P t (within u F v), ?_, fun t => hε ?_⟩
  · have eq : (fun t => P t (within u F v)) = fun t => ∑ n ∈ F, ⟪u n, v⟫_ℂ • turn (-(e n) * t) • u n := funext fun t => by
      rw [within_at, map_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [map_smul, h t n]
    rw [eq]
    refine continuous_finset_sum _ fun n _ => continuous_const.smul (Continuous.smul ?_ continuous_const)
    exact continuous_iff_continuousAt.mpr fun t => (turn_moves (-(e n)) t).continuousAt
  · rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hF F (Finset.Subset.refl F)

omit [CompleteSpace Q] in
/-- A body is a part of itself, with its own law. -/
theorem free_self (P : ℝ → Q ≃ₗᵢ[ℂ] Q) : Free (fun X : Q →L[ℂ] Q => X) P P := fun t X z => by
  rw [carried_at, LinearIsometryEquiv.apply_symm_apply]

omit [CompleteSpace Q] in
/-- If the body is all there is beside the light, all that acts on the light acts on the body. -/
theorem feels_self {κ : Type*} (a : κ → Q →L[ℂ] Q) (s : Finset κ) : Feels (fun X : Q →L[ℂ] Q => X) a a s := fun _ _ _ => rfl

end general

/-- The level `n`: the sequence with a one at the place `n`. -/
noncomputable def level (n : ℕ) : Store ℕ ℂ := only n 1

theorem level_seen (n : ℕ) (x : Store ℕ ℂ) : ⟪level n, x⟫_ℂ = x n := by
  rw [level, only_inner]
  simp

theorem levels_orthonormal : Orthonormal ℂ level := orthonormal_iff_ite.mpr fun n m => by
  rw [level_seen, level, only_at]

theorem zero_at (n : ℕ) : (0 : Store ℕ ℂ) n = 0 := by
  have h := at_smul (0 : ℂ) (0 : Store ℕ ℂ) n
  rw [zero_smul, zero_smul] at h
  exact h

theorem levels_total (x : Store ℕ ℂ) (h : ∀ n, ⟪level n, x⟫_ℂ = 0) : x = 0 := same fun n => by
  rw [← level_seen, h n, zero_at]

/-- **The body alone.** The level `n` turns at its energy `e n`. -/
noncomputable def alone (e : ℕ → ℝ) (t : ℝ) : Store ℕ ℂ ≃ₗᵢ[ℂ] Store ℕ ℂ := swing (fun n => turn (-(e n) * t)) (fun _ => turn_norm _) (LinearIsometryEquiv.refl ℂ ℂ)

theorem alone_turns (e : ℕ → ℝ) : Turns level e (alone e) := fun t n => same fun m => by
  rw [alone, swing_at, at_smul, level, only_at, LinearIsometryEquiv.coe_refl, id_eq]
  split_ifs with h
  · rw [h]
  · rw [smul_zero, smul_zero]

/-- **One level up.** The level `n` goes to the level `n + 1`. -/
noncomputable def up : Store ℕ ℂ →L[ℂ] Store ℕ ℂ := adjoint (lower (· + 1) (add_left_injective 1))

theorem up_small : ‖up‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x => by
  rw [one_mul, up, raise_norm]

/-- No state stays as it is when it goes one level up. -/
theorem up_none {q : Store ℕ ℂ} {c : ℂ} (h : up q = c • q) : q = 0 := by
  by_cases c0 : c = 0
  · have n : ‖up q‖ = ‖q‖ := raise_norm (add_left_injective 1) q
    rw [h, c0, zero_smul, norm_zero] at n
    exact norm_eq_zero.mp n.symm
  · have all : ∀ n, q n = 0 := fun n => by
      induction n with
      | zero =>
        have z : up q 0 = 0 := raise_none (add_left_injective 1) q fun x => Nat.succ_ne_zero x
        rw [h, at_smul, smul_eq_mul] at z
        exact (mul_eq_zero.mp z).resolve_left c0
      | succ n ih =>
        have z : up q (n + 1) = q n := raise_at (add_left_injective 1) q n
        rw [h, at_smul, smul_eq_mul, ih] at z
        exact (mul_eq_zero.mp z).resolve_left c0
    exact same fun n => by rw [all n, zero_at]

variable {κ : Type*}

/-- **No light leaves a state of this body alone.** The wave `k` takes the body one level up with the strength `d k`. Whatever the energies, the frequency and the finite set of levels are: if the light of this frequency has a force on the body, no state of the body stays as it is. -/
theorem wakes (e : ℕ → ℝ) (d : κ → ℂ) (s : Finset κ) (f : κ → ℝ) (v : ℝ) (F : Finset ℕ) : Wakes level e (fun k => d k • up) s f v F := fun q one _ z _ ⟨c, hc⟩ _ => by
  obtain ⟨S, hS⟩ : ∃ S : Finset κ, force (fun k => d k • up) s f v z = ∑ k ∈ S, z k • d k • up := ⟨_, rfl⟩
  have sum : ∑ k ∈ S, z k • d k • up = (∑ k ∈ S, z k * d k) • up := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
  rw [hS, sum] at hc ⊢
  by_cases z0 : ∑ k ∈ S, z k * d k = 0
  · rw [z0, zero_smul]
  · exfalso
    rw [ContinuousLinearMap.smul_apply] at hc
    have stays : up q = ((∑ k ∈ S, z k * d k)⁻¹ * c) • q := by rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ z0, one_smul]
    rw [up_none stays, norm_zero] at one
    exact zero_ne_one one

/-- The energies of a particle in a box are not bounded. -/
theorem box_unbounded (C : ℝ) : ∃ n : ℕ, C < (n : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  have h1 : (1 : ℝ) < n := (le_max_right C 1).trans_lt hn
  exact ⟨n, ((le_max_left C 1).trans_lt hn).trans_le (by nlinarith)⟩

variable [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {s : Finset κ} [DecidableEq κ]

/-- **A body with the energies of a particle in a box has no state of its own in strong light.** This is `Nostate.no_level_state` for the body of this file with the energies `n ^ 2`. `F` is any finite set of levels. -/
theorem box_no_state (pos : ∀ k ∈ s, 0 < f k) (d : κ → ℂ) {i : κ} (hi : i ∈ s) (F : Finset ℕ) {G : ℝ} (G0 : 0 ≤ G) (dG : ∑ k ∈ s, ‖d k‖ ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (E : (Store ℕ ℂ →L[ℂ] Store ℕ ℂ) → (W →L[ℂ] W)) (P : ℝ → Store ℕ ℂ ≃ₗᵢ[ℂ] Store ℕ ℂ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Inside E → Free E P R → Turns level (fun n => (n : ℝ) ^ 2) P → Feels E (fun k => d k • up) g s → (∀ v, Continuous fun t => R t v) → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∀ p : Store ℕ ℂ, ‖p‖ = 1 → c * intensity E (fun k => d k • up) N s f (f i) Φ - δ - ‖beside (κ := κ) (E (1 - within level F)) Φ‖ ≤ ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ := by
  refine no_level_state pos levels_orthonormal levels_total (fun n => (n : ℝ) ^ 2) (fun k => d k • up) hi (wakes _ d s f (f i) F) G0 (le_trans (Finset.sum_le_sum fun k _ => ?_) dG)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) up_small

#print axioms turns_cont
#print axioms free_self
#print axioms feels_self
#print axioms level_seen
#print axioms levels_orthonormal
#print axioms zero_at
#print axioms levels_total
#print axioms alone_turns
#print axioms up_small
#print axioms up_none
#print axioms wakes
#print axioms box_unbounded
#print axioms box_no_state
end Boxatom
