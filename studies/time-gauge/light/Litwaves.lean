import Manyworld
import Manyforce

/- **The bound of `Manywaves` is not empty for light with many waves.** `Litatoms.lit_universes` has universes with bodies in strong light, but only one wave acts on the bodies. Here the bodies act on all waves of any finite set `s`. There are closed universes with a size, in one state that never changes, in which every wave of `s` is strong, and in which the light acts on each body with at least a strength that is written down (`lit_waves`). `many_atoms` puts in two atoms with two levels.

The strength on the body `b` is at least `σ ^ 2 * ∑ r b k ^ 2`, where `r b k` is the coupling to the wave `k` and `σ` is the strength `Strongwaves.low` of each wave. The square of `σ` falls like one over `d log d`, where `d` is the number of the waves. The number `c b` that turns the strength into a change does not depend on the waves. -/
namespace Litwaves
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Populated (sizes does)
open Sharedtime (placed sized does_small side_by_side)
open Twobodies (law_there Pair place inside_place place_apart gap turnover gap_sym turnover_sym)
open Standstill Restless Onlyeven Bodylaw Eachbody Askeach Commontime Strongstate Stirring Manywaves Everylight Litatoms Manyforce Manyworld

/-- Finitely many positive frequencies that are all different have a smallest distance. -/
theorem apart_by {κ : Type*} {s : Finset κ} {f : κ → ℝ} (pos : ∀ k ∈ s, 0 < f k) (diff : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → f k ≠ f l) : ∃ γ : ℝ, 0 < γ ∧ (∀ k ∈ s, γ ≤ f k) ∧ ∀ k ∈ s, ∀ l ∈ s, k ≠ l → γ ≤ |f k - f l| := by
  classical
  have h : ∀ t : Finset ℝ, (∀ x ∈ t, 0 < x) → ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ t, γ ≤ x := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_pos, by simp⟩
    | insert a t ha ih =>
      intro h
      obtain ⟨γ, γ0, le⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
      refine ⟨min γ a, lt_min γ0 (h a (Finset.mem_insert_self a t)), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le x hx)
  obtain ⟨γ, γ0, le⟩ := h (s.image f ∪ ((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => |f p.1 - f p.2|) fun x hx => by
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact pos k hk
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨h3, h4⟩ := Finset.mem_product.mp h1
      exact abs_pos.mpr (sub_ne_zero.mpr (diff _ h3 _ h4 h2))
  refine ⟨γ, γ0, fun k hk => le _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hk)), fun k hk l hl kl => le _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, l), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hl⟩, kl⟩, rfl⟩))⟩

universe u

section bodies
variable {β : Type} [Fintype β] [DecidableEq β] {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] [∀ b, FiniteDimensional ℂ (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {h d : ∀ b, Q b →L[ℂ] Q b}

/-- **What is said about the universes.** The bodies `b` have the law `R` together, and the body `b` acts on the wave `k` of `s` by `r b k` times `d b`. `q` is the largest factor between the energies of the units `N k`. For every error `δ` and every time `T₀` there is a time `T ≥ T₀`. For all units with large energies `f k * N k` there is a closed universe in one state `Φ` that never changes, as in `Manyworld.Bright`:

* every wave of `s` has at least the strength `low q d (1 / 2)`, where `d` is the number of the waves,
* with a chance of more than one half, every wave `k` of `s` has at least `part q d (1 / 2) * N k` and at most `N k` quanta, all at once,
* the light acts on the body `b` at least with the strength `low q d (1 / 2) ^ 2 * ∑ r b k ^ 2`,
* the histories up to the time `T` are those of `Manywaves.Moved`: every body changes at least by `c b` times the strength of the light on it, less `δ`. -/
def Lit {κ : Type*} [Countable κ] (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (d : ∀ b, Q b →L[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (c : β → ℝ) (f : κ → ℝ) (s : Finset κ) (r : β → κ → ℝ) (q : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ F₀ : ℝ, 0 < F₀ ∧ ∀ (N : κ → ℕ) (F : ℝ), F₀ ≤ F → (∀ k ∈ s, F ≤ f k * N k ∧ f k * N k ≤ q * F) →
    ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (Φ : Field κ (Field Unit W)), |e| ≤ 1 ∧
      Bright f s (later e R) (fun k => ∑ b, E b ((r b k : ℂ) • d b)) N (Strongwaves.low q s.card (1 / 2)) (Strongwaves.part q s.card (1 / 2)) (1 / 2) U Φ ∧
      (∀ b, Strongwaves.low q s.card (1 / 2) ^ 2 * ∑ k ∈ s, r b k ^ 2 ≤ strength (placed E b) (fun k => (r b k : ℂ) • d b) N s Φ) ∧
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit W)) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (p : J → ∀ b, Q b), Moved c (fun _ => 0) f (sizes (later e R)) U (does fun k => ∑ b, E b ((r b k : ℂ) • d b)) (placed E) P (fun b k => (r b k : ℂ) • d b) N s Φ T δ χ w ρ p

/-- **There are universes with strong light in all of many waves, for any finite number of bodies.** The body `b` has finitely many levels and the energy `h b`. The quantity `d b` has the square one, and it has no common state with the energy that both only multiply by a number. The couplings of the body `b` to all waves add up to at most `A b`, and `hi` is the highest frequency. Then there are numbers `c b > 0` that depend only on the bodies, on `A` and on `hi`. They are fixed before anything is said about the waves. Now take any finite set `s` of waves with pairwise different positive frequencies up to `hi`, a further wave `o` with the frequency `2` of the size, and couplings `r b k`, such that each body acts on at least one wave. Then there are universes as in `Lit`. -/
theorem lit_waves [FiniteDimensional ℂ W] [Nontrivial W] (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (sym : ∀ b, adjoint (h b) = h b) (dsym : ∀ b, adjoint (d b) = d b) (sq : ∀ b, d b * d b = 1) (none : ∀ b, ∀ q : Q b, ‖q‖ = 1 → (∃ c : ℂ, h b q = c • q) → (∃ c : ℂ, d b q = c • q) → False) {A : β → ℝ} (A0 : ∀ b, 0 ≤ A b) {hi : ℝ} (hi0 : 0 < hi) :
    ∃ (R : ℝ → W ≃ₗᵢ[ℂ] W) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (c : β → ℝ), Lone (∑ b, E b (h b)) R ∧ (∀ b, Lone (h b) (P b)) ∧ (∀ b, 0 < c b) ∧
      ∀ {κ : Type u} [Countable κ] {f : κ → ℝ} {s : Finset κ} {o : κ} {r : β → κ → ℝ}, o ∉ s → f o = 2 → s.Nonempty → (∀ k ∈ s, 0 < f k ∧ f k ≤ hi) → (∀ k ∈ s, ∀ l ∈ s, k ≠ l → f k ≠ f l) → (∀ b, ∑ k ∈ s, |r b k| ≤ A b) → (∀ b, ∃ k ∈ s, r b k ≠ 0) → ∀ {q : ℝ}, 1 ≤ q → Lit E d R P c f s r q := by
  choose P hP contP using fun b => law_there (sym b)
  have symH : adjoint (∑ b, E b (h b)) = ∑ b, E b (h b) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← (hE b).star, sym]
  obtain ⟨R, hR, _⟩ := law_there symH
  obtain ⟨c, c0, all⟩ := every_force.{u} (h := h) (D := fun b => Submodule.span ℝ {d b}) (A := A) A0 hi0 fun b => dipole_stirs (none b)
  refine ⟨R, P, c, hR, hP, c0, fun {κ} _ {f s o r} out two s0 fs diff total acts {q} q1 δ δ0 T₀ => ?_⟩
  classical
  have pos : ∀ k ∈ s, 0 < f k := fun k hk => (fs k hk).1
  obtain ⟨γ, γ0, lo, gaps⟩ := apart_by pos diff
  set σ := Strongwaves.low q s.card (1 / 2) with hσ
  have σ0 : 0 < σ := Strongwaves.low_pos (by linarith) (Finset.card_ne_zero.mpr s0) (by norm_num) (by norm_num)
  -- the size of `d b` is at most one
  have d1 : ∀ b, ‖d b‖ ≤ 1 := fun b => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [same_length (dsym b) (sq b), one_mul]
  have a1 : ∀ b k, ‖(r b k : ℂ) • d b‖ ≤ |r b k| := fun b k => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (d1 b)
  have r2 : ∀ b, 0 < ∑ k ∈ s, r b k ^ 2 := fun b => by
    obtain ⟨k, hk, k0⟩ := acts b
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨k, hk, by positivity⟩
  -- both errors are small beside the strength
  obtain ⟨x, x0, xδ, xb⟩ := Commontime.low (e := fun b => σ ^ 2 * (∑ k ∈ s, r b k ^ 2) / 2 / (4 * ∑ k ∈ s, r b k ^ 2 + 1)) (fun b => by have := r2 b; positivity) δ0
  have t0 : ∀ b, 0 ≤ 8 * (∑ k ∈ s, |r b k|) ^ 2 / (γ * (σ ^ 2 * (∑ k ∈ s, r b k ^ 2) / 2)) := fun b => by have := r2 b; positivity
  obtain ⟨T, T1, T0, all⟩ := all γ x (max T₀ (∑ b, 8 * (∑ k ∈ s, |r b k|) ^ 2 / (γ * (σ ^ 2 * (∑ k ∈ s, r b k ^ 2) / 2)))) γ0 x0
  obtain ⟨r₁, N₀, r1, all⟩ := all (∑ k ∈ s, ‖∑ b, E b ((r b k : ℂ) • d b)‖) (Finset.sum_nonneg fun k _ => norm_nonneg _)
  obtain ⟨F₁, F1, there⟩ := strong_worlds hR (fun k => ∑ b, E b ((r b k : ℂ) • d b)) out two pos s0 (ε := 1 / 2) (by norm_num) (by norm_num) q1 (K := 1) one_ne_zero
  refine ⟨T, (le_max_left _ _).trans T1, T0, max F₁ (hi * N₀), lt_max_of_lt_left F1, fun N F big units => ?_⟩
  obtain ⟨e, U, K, Ψ, small, bright⟩ := there N F ((le_max_left _ _).trans big) units
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at bright
  have many : ∀ k ∈ s, N₀ ≤ N k := fun k hk => by
    have k1 := ((le_max_right _ _).trans big).trans (units k hk).1
    have k2 := mul_le_mul_of_nonneg_right (fs k hk).2 (Nat.cast_nonneg (α := ℝ) (N k))
    exact_mod_cast le_of_mul_le_mul_left (k1.trans k2) hi0
  have B := sized (side_by_side hE apart hP hR (fun b (k : κ) => (r b k : ℂ) • d b) s e)
  obtain ⟨J, y, χ, w, ρ, p, M⟩ := all (fun b => b) f s (fun b k => (r b k : ℂ) • d b) (placed E) P (sizes (later e R)) (does fun k => ∑ b, E b ((r b k : ℂ) • d b)) U N _
    ⟨lo, fun k hk => (fs k hk).2, fun b => (Finset.sum_le_sum fun k _ => a1 b k).trans (total b), does_small le_rfl, fun b k _ z => dipole_real (dsym b) (r b k) z⟩
    B bright.law bright.one (Anystate.never_hardly bright.one (fun t => ⟨1, by rw [bright.still t, one_smul]⟩) T r1.le) many
  refine ⟨e, U, _, small, bright, fun b => ?_, J, y, χ, w, ρ, p, ⟨M.common.weaker x0.le xδ, fun b m hm t t0 tT => (M.light b m hm t t0 tT).trans xδ, fun b m hm S => ?_, fun b => ?_⟩⟩
  · refine le_trans ?_ (many_low γ0 T0 lo gaps bright.one b (dsym b) (sq b) (contP b) M)
    have R0 := r2 b
    have k1 := (le_div_iff₀ (by positivity)).mp (xb b)
    have k2 : 8 * (∑ k ∈ s, |r b k|) ^ 2 / (γ * T) ≤ σ ^ 2 * (∑ k ∈ s, r b k ^ 2) / 2 := by
      have long := (Finset.single_le_sum (f := fun b => 8 * (∑ k ∈ s, |r b k|) ^ 2 / (γ * (σ ^ 2 * (∑ k ∈ s, r b k ^ 2) / 2))) (fun b _ => t0 b) (Finset.mem_univ b)).trans ((le_max_right _ _).trans T1)
      rw [div_le_iff₀ (by positivity)] at long ⊢
      linarith
    have k3 : σ ^ 2 * ∑ k ∈ s, r b k ^ 2 ≤ ∑ k ∈ s, r b k ^ 2 * (⟪Anymatter.world Anymatter.floor o K 1 Ψ, dim k (N k) (Anymatter.world Anymatter.floor o K 1 Ψ)⟫_ℂ).re ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ σ0.le (bright.strong k hk) 2) (sq_nonneg _)
    linarith
  · obtain ⟨X, X1, t, t0, tT, more⟩ := M.moves b m hm S
    exact ⟨X, X1, t, t0, tT, by linarith⟩
  · obtain ⟨X, X1, t, t0, tT, more⟩ := M.changes b
    exact ⟨X, X1, t, t0, tT, by linarith⟩

end bodies

/-- **Two atoms in many waves.** The levels of the atom `b` have the distance `ω b`, which is not zero. The two atoms can be equal. The atom `b` acts on the wave `k` with the strength `r b k`. There are universes as in `lit_waves`. -/
theorem many_atoms {ω A : Bool → ℝ} (w0 : ∀ b, ω b ≠ 0) (A0 : ∀ b, 0 ≤ A b) {hi : ℝ} (hi0 : 0 < hi) :
    ∃ (R : ℝ → Pair Bool ≃ₗᵢ[ℂ] Pair Bool) (P : ∀ _ : Bool, ℝ → Twobodies.One Bool ≃ₗᵢ[ℂ] Twobodies.One Bool) (c : Bool → ℝ), Lone (∑ b, place b (gap (ω b))) R ∧ (∀ b, Lone (gap (ω b)) (P b)) ∧ (∀ b, 0 < c b) ∧
      ∀ {κ : Type u} [Countable κ] {f : κ → ℝ} {s : Finset κ} {o : κ} {r : Bool → κ → ℝ}, o ∉ s → f o = 2 → s.Nonempty → (∀ k ∈ s, 0 < f k ∧ f k ≤ hi) → (∀ k ∈ s, ∀ l ∈ s, k ≠ l → f k ≠ f l) → (∀ b, ∑ k ∈ s, |r b k| ≤ A b) → (∀ b, ∃ k ∈ s, r b k ≠ 0) → ∀ {q : ℝ}, 1 ≤ q → Lit (Q := fun _ : Bool => Twobodies.One Bool) (place (n := Bool)) (fun _ => turnover 1) R P c f s r q :=
  lit_waves (Q := fun _ : Bool => Twobodies.One Bool) (d := fun _ => turnover 1) inside_place place_apart (fun b => gap_sym (ω b)) (fun _ => turnover_sym 1) (fun _ => turn_twice) (fun b => no_common (w0 b)) A0 hi0

#print axioms apart_by
#print axioms lit_waves
#print axioms many_atoms
end Litwaves
