import Partslight
import Commontime

/- **One body in a selection of the histories.** The histories have one classical wave each, and the body has a state of its own in each of them. `Bodybound` is about a body that follows the law of its own in given waves. Here this is used for the histories. If the body hardly changes in a selection `S` of them, then the states that follow the law of the body hardly change either (`quiet_states`). So the body changes at least as much as the light in these histories is strong at the place of the body (`selected_moves`). -/
namespace Selectedbody
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Friedmann (step)
open Ownstate (own_shows)
open Standstill Restless Onlyeven Bodylaw Eachbody Askeach Stirring Drivenbody Bodybound

universe u

/-- **What `Bodybound.body_bound` says about the numbers `c` and `x`.** The body has the energy `h`, the forces on it are in `D`, its coupling to the light is at most `A`, and the frequencies are between `lo` and `H`. For any finite set of such waves: if no quantity of the body changes by more than `y` in the time from `t₀ - x` to `t₀ + x`, then the light at the time `t₀` is not stronger than `e` by more than `(y + δ) / c`. -/
def Works {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (h : Q →L[ℂ] Q) (D : Submodule ℝ (Q →L[ℂ] Q)) (A H c e lo δ x : ℝ) : Prop :=
  ∀ {κ : Type u} {J : Type} [Fintype J] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {m : J → ℝ → Q ≃ₗᵢ[ℂ] Q} {a : κ → Q →L[ℂ] Q} {f : κ → ℝ} {s : Finset κ} {z : J → κ → ℂ} {p : J → ℝ} {q : J → Q},
    Driven P m h a f s z p q A → (∀ k ∈ s, lo ≤ f k) → (∀ k ∈ s, f k ≤ H) → (∀ k ∈ s, ∀ z : ℂ, z • a k + adjoint (z • a k) ∈ D) → ∀ t₀ y : ℝ, Quietly m p q t₀ x y →
      c * (∑ j, p j * ‖forced a f s z t₀ j (m j t₀ (q j))‖ ^ 2 - e) ≤ y + δ

theorem works {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {h : Q →L[ℂ] Q} {D : Submodule ℝ (Q →L[ℂ] Q)} {A H c₀ e : ℝ} (A0 : 0 ≤ A) (H0 : 0 < H) (c0 : 0 < c₀) (e0 : 0 ≤ e) (ans : Answer h D (2 * A) c₀ e) :
    ∃ c : ℝ, 0 < c ∧ ∀ lo δ : ℝ, 0 < lo → 0 < δ → ∃ x : ℝ, 0 < x ∧ Works.{u} h D A H c e lo δ x := body_bound A0 H0 c0 e0 ans

variable {κ : Type u} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] [∀ b, FiniteDimensional ℂ (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {h : ∀ b, Q b →L[ℂ] Q b} {a : ∀ b, κ → Q b →L[ℂ] Q b} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {T ε : ℝ}

/-- The chances of the selected histories. The others have the weight zero. -/
noncomputable def chosen (χ : J → Field κ W) (S : Finset J) (j : J) : ℝ := by classical exact if j ∈ S then ‖χ j‖ ^ 2 else 0

omit [Countable κ] [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem chosen_sum (S : Finset J) (F : J → ℝ) : ∑ j, chosen χ S j * F j = ∑ j ∈ S, ‖χ j‖ ^ 2 * F j := by
  classical
  have e : ∀ j, chosen χ S j * F j = if j ∈ S then ‖χ j‖ ^ 2 * F j else 0 := fun j => by
    rw [chosen]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_ite_mem, Finset.univ_inter]

/-- The body with its laws, in the form that `Bodybound` needs. -/
theorem driven_body (B : Bodies E P h a R g s) (M : Waves f R U g N s T ε χ w ρ) {b : β} {q : J → Q b} (has : Has (E b) χ q) {A : ℝ} (aA : ∑ k ∈ s, ‖a b k‖ ≤ A) {m : J → ℝ → Q b ≃ₗᵢ[ℂ] Q b} (hm : ∀ j, Evolves (P b) (m j) (drive (a b) (fun k => -f k) s fun k => ρ j k * w j k)) (S : Finset J) :
    Driven (P b) m (h b) (a b) f s (fun j k => (ρ j k : ℂ) * w j k) (chosen χ S) q A where
  alone := rate_of (B.energy b).2.1 (B.energy b).2.2
  law := hm
  small := M.force_le
  weight j := by rw [chosen]; split_ifs <;> positivity
  weights := by
    have k := chosen_sum (χ := χ) S fun _ => 1
    simp only [mul_one] at k
    rw [k, ← M.chances]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  unit := has.unit
  coupling := aA

/-- **If the body hardly changes in the selected histories, the states with the law of the body hardly change either.** -/
theorem quiet_states (B : Bodies E P h a R g s) (M : Waves f R U g N s T ε χ w ρ) (e0 : 0 ≤ ε) {b : β} {q : J → Q b} (has : Has (E b) χ q) {m : J → ℝ → Q b ≃ₗᵢ[ℂ] Q b} (hm : ∀ j, Evolves (P b) (m j) (drive (a b) (fun k => -f k) s fun k => ρ j k * w j k)) (S : Finset J) {x Y : ℝ} (xT : 2 * x ≤ T)
    (calm : ∀ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 → ∀ t, 0 ≤ t → t ≤ T → change U χ S (beside (E b X)) t ≤ Y) : Quietly m (chosen χ S) q (T / 2) x (2 * Y + 4 * (T * ε)) := fun X x1 t t' h1 h2 h3 h4 => by
  have hE := B.inside b
  choose μ m' hμ hm' free using fun j => body_laws (f := f) B fun k => (ρ j k : ℂ) * w j k
  have shown : ∀ j t, ((‖χ j‖ ^ 2 : ℝ) : ℂ) * mean (m j) (q j) X t = mean (law f (μ j)) (χ j) (beside (E b X)) t := fun j t => by
    have F : Free (fun X => beside (κ := κ) (E b X)) (m' j b) (law f (μ j)) := fun t X z => Ownmoves.law_beside (free j b t X) z
    have o := own_shows hE (keeps_state F (has.own j) t) X
    rw [LinearIsometryEquiv.norm_map] at o
    rw [Lawstands.one_law (hm j) (hm' j b), mean, mean, o]
  have T0 : ∀ t, 0 ≤ t → t ≤ T → 0 ≤ T := fun t t0 tT => t0.trans tT
  have near : ∀ t, 0 ≤ t → t ≤ T → ∑ j ∈ S, ‖mean U (χ j) (beside (E b X)) t - mean (law f (μ j)) (χ j) (beside (E b X)) t‖ ≤ 2 * (T * ε) := fun t t0 tT => by
    have η0 := mul_nonneg (T0 t t0 tT) e0
    have k := means_near (N := fun _ => U) (M := fun j => law f (μ j)) M.chances η0 ((M.obeys t t0 tT μ hμ).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_right tT e0) 2)) (beside (E b X))
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => norm_nonneg _).trans (k.trans (mul_le_mul_of_nonneg_right ?_ η0))
    have := ((hE.next (κ := κ)).small X).trans x1
    linarith
  have t0 : 0 ≤ t := by linarith
  have tT : t ≤ T := by linarith
  have t0' : 0 ≤ t' := by linarith
  have tT' : t' ≤ T := by linarith
  rw [chosen_sum]
  have each : ∀ j ∈ S, ‖χ j‖ ^ 2 * ‖mean (m j) (q j) X t - mean (m j) (q j) X t'‖ ≤ (‖mean U (χ j) (beside (E b X)) t - mean U (χ j) (beside (E b X)) 0‖ + ‖mean U (χ j) (beside (E b X)) t' - mean U (χ j) (beside (E b X)) 0‖) + (‖mean U (χ j) (beside (E b X)) t - mean (law f (μ j)) (χ j) (beside (E b X)) t‖ + ‖mean U (χ j) (beside (E b X)) t' - mean (law f (μ j)) (χ j) (beside (E b X)) t'‖) := fun j _ => by
    have e : ‖χ j‖ ^ 2 * ‖mean (m j) (q j) X t - mean (m j) (q j) X t'‖ = ‖mean (law f (μ j)) (χ j) (beside (E b X)) t - mean (law f (μ j)) (χ j) (beside (E b X)) t'‖ := by
      rw [← shown, ← shown, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [e]
    set A := mean (law f (μ j)) (χ j) (beside (E b X)) t
    set A' := mean (law f (μ j)) (χ j) (beside (E b X)) t'
    set C := mean U (χ j) (beside (E b X)) t
    set C' := mean U (χ j) (beside (E b X)) t'
    set Z := mean U (χ j) (beside (E b X)) 0
    rw [show A - A' = ((C - Z) - (C' - Z)) + (-(C - A) + (C' - A')) by ring]
    refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ((norm_add_le _ _).trans_eq ?_))
    rw [norm_neg]
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have c1 := calm X x1 t t0 tT
  have c2 := calm X x1 t' t0' tT'
  have n1 := near t t0 tT
  have n2 := near t' t0' tT'
  rw [change] at c1 c2
  linarith

/-- **The body changes in every selection of the histories, at least as much as the light in them is strong.** `S` is any set of the histories. Some quantity of the body with a size of at most one changes in them by more than `c / 2` times the strength of the light in them, less `e`. The strength is taken at the time `T / 2`. -/
theorem selected_moves (B : Bodies E P h a R g s) (M : Waves f R U g N s T ε χ w ρ) (e0 : 0 ≤ ε) {b : β} {q : J → Q b} (has : Has (E b) χ q) {D : Submodule ℝ (Q b →L[ℂ] Q b)} {A H c e lo δ x : ℝ} (work : Works.{u} (h b) D A H c e lo δ x) (aA : ∑ k ∈ s, ‖a b k‖ ≤ A) (low : ∀ k ∈ s, lo ≤ f k) (high : ∀ k ∈ s, f k ≤ H) (inD : ∀ k ∈ s, ∀ z : ℂ, z • a b k + adjoint (z • a b k) ∈ D)
    {m : J → ℝ → Q b ≃ₗᵢ[ℂ] Q b} (hm : ∀ j, Evolves (P b) (m j) (drive (a b) (fun k => -f k) s fun k => ρ j k * w j k)) (xT : 2 * x ≤ T) (small : 4 * (T * ε) < δ) (S : Finset J) :
    ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c / 2 * (∑ j ∈ S, ‖χ j‖ ^ 2 * ‖forced (a b) f s (fun j k => (ρ j k : ℂ) * w j k) (T / 2) j (m j (T / 2) (q j))‖ ^ 2 - e) - δ < change U χ S (beside (E b X)) t := by
  by_contra none
  push_neg at none
  have quiet := quiet_states B M e0 has hm S xT none
  have k := work (driven_body B M has aA hm S) low high inD (T / 2) _ quiet
  rw [chosen_sum] at k
  linarith

#print axioms works
#print axioms chosen_sum
#print axioms driven_body
#print axioms quiet_states
#print axioms selected_moves
end Selectedbody
