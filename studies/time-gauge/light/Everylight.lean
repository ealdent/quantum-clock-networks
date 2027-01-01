import Manywaves
import Atomalways

/- **What the bound of `Manywaves` says about matter.** Two conditions on the matter are enough. They do not speak about waves. If no force of the light is hidden by a state (`Stirring.Stirs`), then every body on which the light acts with more than a chosen strength `e` changes at least by a fixed number times the rest (`every_light`). If no state is left alone by the energy and a force of the light (`Stirring.Stirsall`), then `e` is not needed (`every_force`). An atom with two levels is an example (`atom_light`). In the unchanging state itself such a body has no state of its own (`no_own_state`). -/
namespace Everylight
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Truelight (glow)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Pushed
open Onlyeven Askeach Commontime Notalone Stirring Manywaves

universe u v

section bodies
variable {K : Type} {Qk : K → Type*} [∀ i, NormedAddCommGroup (Qk i)] [∀ i, InnerProductSpace ℂ (Qk i)] [∀ i, CompleteSpace (Qk i)] {h : ∀ i, Qk i →L[ℂ] Qk i} {D : ∀ i, Submodule ℝ (Qk i →L[ℂ] Qk i)} {A c e : K → ℝ} {hi : ℝ}

/-- **Every body on which light acts changes, however many waves the light has.** No force of the light is hidden by a state of the body (`Stirs`). This holds if the body has no mean force in its states of fixed energy (`Stirring.no_mean_stirs`). Choose a strength `e i > 0`, as small as you like. Then there is a number `c i > 0`, and every body on which the light acts more strongly than `e i` changes by `c i` times the rest. The number `c i` depends only on the energy, on the set of the forces, on the bound `A i` for the coupling, on the highest frequency, and on `e i`. -/
theorem every_light [Fintype K] [∀ i, FiniteDimensional ℂ (Qk i)] (A0 : ∀ i, 0 ≤ A i) (hi0 : 0 < hi) (S : ∀ i, Stirs (h i) (D i)) (e0 : ∀ i, 0 < e i) : ∃ c : K → ℝ, (∀ i, 0 < c i) ∧ Bound.{u, v} h D A hi c e := by
  choose c₀ c0 ans using fun i => answers (S i) (2 * A i) (e0 i)
  exact many_waves A0 hi0 c0 (fun i => (e0 i).le) ans

/-- **If no state is left alone by the energy and a force of the light, the change is at least a fixed number times the strength of the light.** -/
theorem every_force [Fintype K] [∀ i, FiniteDimensional ℂ (Qk i)] (A0 : ∀ i, 0 ≤ A i) (hi0 : 0 < hi) (S : ∀ i, Stirsall (h i) (D i)) : ∃ c : K → ℝ, (∀ i, 0 < c i) ∧ Bound.{u, v} h D A hi c fun _ => 0 := by
  choose c₀ c0 ans using fun i => answers_all (S i) (2 * A i)
  exact many_waves A0 hi0 c0 (fun _ => le_rfl) ans

/-- **In the unchanging state itself, a body on which light acts has no state of its own.** No histories are needed to say this. The quantifiers are those of `Manywaves.Bound`. For every state `p` of the body, the part of `Φ` in which the body is not in `p` has at least the length `c` times the strength of the light on the body, less `e`, up to `δ`. So the body is entangled with the light or with other bodies. -/
def Entangled (h : ∀ i, Qk i →L[ℂ] Qk i) (D : ∀ i, Submodule ℝ (Qk i →L[ℂ] Qk i)) (A : K → ℝ) (hi : ℝ) (c e : K → ℝ) : Prop :=
  ∀ lo δ : ℝ, 0 < lo → 0 < δ → ∀ G : ℝ, 0 ≤ G → ∃ N₀ : ℕ,
    ∀ {κ : Type u} [Countable κ] [DecidableEq κ] {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {β : Type} [Fintype β] [DecidableEq β] (kind : β → K)
      (f : κ → ℝ) (s : Finset κ) (a : ∀ b, κ → Qk (kind b) →L[ℂ] Qk (kind b)) (E : ∀ b, (Qk (kind b) →L[ℂ] Qk (kind b)) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Qk (kind b) ≃ₗᵢ[ℂ] Qk (kind b)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
    Between lo hi G (fun b => A (kind b)) (fun b => D (kind b)) f s a g → Bodies E P (fun b => h (kind b)) a R g s → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
    ∀ b, ∀ p : Qk (kind b), ‖p‖ = 1 → c (kind b) * (strength (E b) (a b) N s Φ - e (kind b)) - δ ≤ ‖other (fun X => beside (κ := κ) (E b X)) p Φ‖

theorem no_own_state (all : Bound.{u, v} h D A hi c e) : Entangled.{u, v} h D A hi (fun i => c i / 6) e := fun lo δ lo0 δ0 G G0 => by
  have d0 : 0 < min δ (δ ^ 2 / 8) := lt_min δ0 (by positivity)
  obtain ⟨T, -, -, all⟩ := all lo _ 0 lo0 d0
  obtain ⟨r, N₀, r0, all⟩ := all G G0
  refine ⟨N₀, fun {κ _ _ W _ _ _ β _ _} kind f s a E P R g U N Φ L B hU one rest big b p p1 => ?_⟩
  obtain ⟨J, _, χ, w, ρ, q, M⟩ := all kind f s a E P R g U N Φ L B hU one (Anystate.never_hardly one rest T r0.le) big
  obtain ⟨X, x1, t, t0, tT, more⟩ := M.changes b
  have k := more.trans_le (change_small B.inside M.common p1 x1 t0 tT d0.le)
  set η := ‖other (fun X => beside (κ := κ) (E b X)) p Φ‖ with hη
  have n0 : 0 ≤ η := norm_nonneg _
  have d1 : min δ (δ ^ 2 / 8) ≤ δ := min_le_left _ _
  have d2 : min δ (δ ^ 2 / 8) ≤ δ ^ 2 / 8 := min_le_right _ _
  have r : √(η ^ 2 + 2 * min δ (δ ^ 2 / 8)) ≤ η + δ / 2 := by
    rw [show η + δ / 2 = √((η + δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  show c (kind b) / 6 * _ - δ ≤ η
  linarith

end bodies

/-- **An atom with two levels is never left alone.** The distance `ω` of its levels is not zero, and the light acts on it by its dipole `flip 1`. -/
theorem atom_stirs {ω : ℝ} (ω0 : ω ≠ 0) : Stirsall ((ω : ℂ) • upper) (Submodule.span ℝ {flip 1}) := dipole_stirs fun q one e1 e2 => by
  have k := Atomalways.atom_hit one ω 1 1
  rw [one_smul, (pushed_zero one).mpr e1, (pushed_zero one).mpr e2, norm_zero, add_zero, norm_one, abs_one, one_mul] at k
  have : 0 < min (|ω| / 2) 1 := lt_min (by have := abs_pos.mpr ω0; positivity) one_pos
  linarith

/-- If the coupling to each wave is a number times the dipole, every force of the light is in this set. So the condition `Between.forces` holds, whatever the phases of the coupling are. -/
theorem atom_forces (r z : ℂ) : z • (r • flip 1) + adjoint (z • (r • flip 1)) ∈ Submodule.span ℝ {flip 1} := dipole_real (Inquanta.flip_sym 1) r z

/-- **Atoms with two levels in any light.** The levels have the distance `ω`, and the light acts on the atoms by their dipole, with a coupling of at most `A` to all waves together. The number `c` depends only on `ω`, `A` and the highest frequency `hi`. The conclusion is `Manywaves.Bound` for one kind of body. -/
theorem atom_light {ω A hi : ℝ} (ω0 : ω ≠ 0) (A0 : 0 ≤ A) (hi0 : 0 < hi) : ∃ c : Unit → ℝ, (∀ i, 0 < c i) ∧ Bound.{u, v} (Qk := fun _ : Unit => Two) (fun _ => (ω : ℂ) • upper) (fun _ => Submodule.span ℝ {flip 1}) (fun _ => A) hi c fun _ => 0 := by
  have : ∀ _ : Unit, FiniteDimensional ℂ Two := fun _ => Evenatom.two_fin
  exact every_force (Qk := fun _ : Unit => Two) (fun _ => A0) hi0 fun _ => atom_stirs ω0

#print axioms every_light
#print axioms every_force
#print axioms no_own_state
#print axioms atom_stirs
#print axioms atom_forces
#print axioms atom_light
end Everylight
