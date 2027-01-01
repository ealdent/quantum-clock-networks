import Notstill
import Nothingtuned
import Alltogether

/- **There is a closed universe to which the theorems of `Notstill` apply.** The theorems speak about every unchanging state with strong light. Here it is shown that this is not empty: there are closed universes with a size, an atom and light in one state that never changes, in which the atom is entangled with the rest by at least a fixed amount, and changes in the histories by at least a fixed amount (`there_is`). The amount does not depend on the number of quanta. The state is the one of `Nothingtuned`. -/
namespace Tieduniverse
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Waveclocks (energy)
open Populated (sizes does)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Onestate (only_l)
open Anymatter (world floor floors)
open Restless Onlyeven Everystate Alwaysmoves Notalone Notstill

variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k l : κ}

/-- If a wave has nearly a sharp strength `ρ` in a state, then this is nearly its mean strength. -/
theorem mean_near {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A : V →L[ℂ] V} {x : V} (one : ‖x‖ = 1) {ρ δ : ℝ} (near : ‖A x - (ρ : ℂ) • x‖ ≤ δ) : ρ - δ ≤ (⟪x, A x⟫_ℂ).re := by
  have e : ⟪x, A x⟫_ℂ = ⟪x, A x - (ρ : ℂ) • x⟫_ℂ + ρ := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, one]
    simp
  have b := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) x (A x - (ρ : ℂ) • x)).trans_eq (by rw [one, one_mul]))
  rw [e, Complex.add_re, Complex.ofReal_re]
  linarith [(abs_le.mp (b.trans near)).1]

section matter
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {g : Q →L[ℂ] Q} {N : κ → ℕ} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {Φ : Field κ (Field Unit Q)} {T c c' : ℝ}

/-- **A closed universe in one state that never changes, in which the matter is entangled and changes.** The universe has the law `U`. It consists of its size, matter with the law `P`, and light, and the matter acts on the wave `l` by `g`. The state `Φ` never changes. In it the matter has no state of its own: for every state `p`, the root of the chance not to find the matter in `p` is at least `c`. And there are histories of `Φ` in which the matter has a state of its own and obeys Schrödinger's equation in a classical wave, up to the error `c` and up to the time `T`, and something about it changes there by more than `c`. -/
def Tied (f : κ → ℝ) (k l : κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g : Q →L[ℂ] Q) (N : κ → ℕ) (T c : ℝ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Φ : Field κ (Field Unit Q)) : Prop :=
  (Evolves (law f (sizes P)) U fun _ => glow (does (only_l g l)) N {k, l}) ∧ ‖Φ‖ = 1 ∧ (∀ t, U t Φ = Φ) ∧
    (∀ p : Q, ‖p‖ = 1 → c ≤ ‖other (fun B => beside (κ := κ) (beside (κ := Unit) B)) p Φ‖) ∧
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q), Ownstate.Owned f (sizes P) U (fun B => beside B) (fun _ => g) N {l} Φ T c χ w ρ q ∧
      ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c < Standstill.stir (fun _ => U) χ (beside (beside B)) t

/-- A closed universe with matter and light in one state `Φ` that never changes, in which the wave `l` has at least one half of the largest strength. -/
def Strong (f : κ → ℝ) (k l : κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g : Q →L[ℂ] Q) (N : κ → ℕ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Φ : Field κ (Field Unit Q)) : Prop :=
  (Evolves (law f (sizes P)) U fun _ => glow (does (only_l g l)) N {k, l}) ∧ ‖Φ‖ = 1 ∧ (∀ t, U t Φ = Φ) ∧ 1 / 2 ≤ (⟪Φ, dim l (N l) Φ⟫_ℂ).re

/-- What the theorems of `Notstill` say about every such universe. The matter has the energy `h`, up to a constant. -/
def Facts (f : κ → ℝ) (k l : κ) (h g : Q →L[ℂ] Q) (T c : ℝ) (N₀ : ℕ) : Prop :=
  ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (N : κ → ℕ) (Φ : Field κ (Field Unit Q)), Alone h P → N₀ ≤ N l → Strong f k l P g N U Φ → Tied f k l P g N T c U Φ

/-- If matter acts on the wave `l` only, the other waves do not matter for the interaction. -/
theorem one_wave (kl : k ≠ l) (hU : Evolves (law f (sizes P)) U fun _ => glow (does (only_l g l)) N {k, l}) : Evolves (law f (sizes P)) U fun _ => glow (does fun _ : κ => g) N {l} := by
  rw [Alltogether.does_only, Onestate.glow_pair _ _ kl] at hU
  exact hU

/-- **What `Notstill` says about a universe with strong light.** -/
theorem facts [FiniteDimensional ℂ Q] (kl : k ≠ l) (fl : 0 < f l) (h g : Q →L[ℂ] Q) (bright : Bright h (fun _ => g) {l} f (f l)) : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, Facts f k l h g T c N₀ := by
  have pos : ∀ j ∈ ({l} : Finset κ), 0 < f j := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact fl
  obtain ⟨c, c0, ch⟩ := universe_changes pos h (fun _ => g) (Finset.mem_singleton_self l) bright
  obtain ⟨c', c1, ti⟩ := universe_tied pos h (fun _ => g) (Finset.mem_singleton_self l) bright
  obtain ⟨T, T0, N₀, ch⟩ := ch (min (c / 4) (c' / 4)) (by positivity)
  obtain ⟨N₁, ti⟩ := ti (min (c' / 4) 1) (by positivity) (min_le_right _ _)
  refine ⟨min (c / 4) (c' / 4), by positivity, T, T0, max N₀ N₁, fun P U N Φ alone many ⟨hU, one, still, big⟩ => ?_⟩
  have never : ∀ t, ∃ p : ℂ, U t Φ = p • Φ := fun t => ⟨1, by rw [still t, one_smul]⟩
  have b0 : ∀ j ∈ ({l} : Finset κ), N₀ ≤ N j := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact (le_max_left _ _).trans many
  have b1 : ∀ j ∈ ({l} : Finset κ), N₁ ≤ N j := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact (le_max_right _ _).trans many
  have hU₁ := one_wave kl hU
  refine ⟨hU, one, still, fun p hp => (min_le_right _ _).trans (le_trans ?_ (ti P U N Φ alone hU₁ one never b1 p hp)), ?_⟩
  · linarith [mul_le_mul_of_nonneg_left big c1.le, min_le_left (c' / 4) 1]
  · obtain ⟨J, x, χ, w, ρ, q, own, B, b1, t, t0, tT, more⟩ := ch P U N Φ alone hU₁ one never b0
    refine ⟨J, x, χ, w, ρ, q, own, B, b1, t, t0, tT, lt_of_le_of_lt ?_ more⟩
    linarith [mul_le_mul_of_nonneg_left big c0.le, min_le_left (c / 4) (c' / 4)]

omit [DecidableEq κ] in
/-- The universe `world` made from a state `Ψ` of matter and light has the same strength of the wave `l`. -/
theorem world_strong {E : ℝ} {Ψ : Field κ Q} (kl : k ≠ l) (one : ‖Ψ‖ = 1) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (F0 : 0 < f l * N l) (lo : f l * N l / 2 ≤ E) (hi : E ≤ 3 / 4 * (f l * N l)) (sharp : ‖dim l (N l) Ψ - ((√(min (E / (f l * N l)) 1) : ℝ) : ℂ) • Ψ‖ ≤ 1 / 10) :
    ‖world floor k M K Ψ‖ = 1 ∧ 1 / 2 ≤ (⟪world floor k M K Ψ, dim l (N l) (world floor k M K Ψ)⟫_ℂ).re := by
  have fl := floors (fun _ => LinearIsometryEquiv.refl ℂ Q) 0
  have o : ‖world floor k M K Ψ‖ = 1 := (Anymatter.world_norm fl M K0 Ψ).trans one
  refine ⟨o, ?_⟩
  have near := (Anymatter.world_near (k := k) fl M K0 (Ne.symm kl) (N l) ((√(min (E / (f l * N l)) 1) : ℝ) : ℂ) Ψ).trans_le sharp
  have b := (Nothingtuned.strength_between F0 lo hi).1
  have r : 6 / 10 ≤ √(min (E / (f l * N l)) 1) := by nlinarith [Real.sqrt_nonneg (min (E / (f l * N l)) 1)]
  linarith [mean_near o near]

theorem strong_world {E : ℝ} {Ψ : Field κ Q} (kl : k ≠ l) (one : ‖Ψ‖ = 1) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) (F0 : 0 < f l * N l) (lo : f l * N l / 2 ≤ E) (hi : E ≤ 3 / 4 * (f l * N l)) (sharp : ‖dim l (N l) Ψ - ((√(min (E / (f l * N l)) 1) : ℝ) : ℂ) • Ψ‖ ≤ 1 / 10)
    (hU : Evolves (law f (sizes P)) U fun _ => glow (does (only_l g l)) N {k, l}) (still : ∀ t, U t (world floor k M K Ψ) = world floor k M K Ψ) : Strong f k l P g N U (world floor k M K Ψ) :=
  have h := world_strong kl one M K0 F0 lo hi sharp
  ⟨hU, h.1, still, h.2⟩

end matter

section atom

/-- The law of the size and the atom, for the theorems of `Notstill`. -/
theorem atom_alone (e ω : ℝ) : Alone ((ω : ℂ) • upper) (Oneatom.beats e ω) :=
  ⟨⟨e, Evenchance.atom_behind e ω⟩, fun v => by
    refine Stored.same fun b => ?_
    rw [Evenchance.beats_at, mul_zero, show turn 0 = 1 by simp [turn], one_mul]⟩

/-- There is a universe of this kind with an atom. The energy `e` is a small constant. -/
def Atomthere (f : κ → ℝ) (k l : κ) (ω a : ℝ) (N : κ → ℕ) : Prop :=
  ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (Φ : Field κ (Field Unit Two)), |e| ≤ 1 ∧ Strong f k l (Oneatom.beats e ω) (flip a) N U Φ

/-- One such universe, if the numbers of quanta are large enough for `Nothingtuned`. -/
theorem strong_of {ω a c₀ E : ℝ} {N : κ → ℕ} {K M₀ : ℕ} (kl : k ≠ l) (K0 : K ≠ 0) (al : Nothingtuned.Allstates f k l ω a (1 / 2) N 0 c₀ 1 K M₀) {U' : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two} {Ψ : Field κ Two} (hU' : Evolves (law f (Lawstands.beats ω)) U' fun _ => glow (fun _ => flip a) N {l}) (one : ‖Ψ‖ = 1) (rest : ∀ t, U' t Ψ = turn (-E * t) • Ψ) (only_l' : ∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = 0) (lo : f l * N l / 2 ≤ E) (hi : E ≤ 3 / 4 * (f l * N l)) (F0 : 0 < f l * N l)
    (z : E - energy f ((0 : κ →₀ ℕ).erase l) = E) (sharp : ‖dim l (N l) Ψ - ((√(min (E / (f l * N l)) 1) : ℝ) : ℂ) • Ψ‖ ≤ 1 / 10) : Atomthere f k l ω a N :=
  Exists.elim (Nothingtuned.even_near (show 0 ≤ E by linarith)) fun M hM => Exists.elim (Nothingtuned.law_there (f := f) (2 * M - E) ω (only_l (flip a) l) N {k, l}) fun U hU =>
    ⟨2 * M - E, U, world floor k M K Ψ, hM, strong_world kl one M K0 F0 lo hi sharp hU (al U' U Ψ 0 E (2 * M - E) M hU' hU one rest only_l' rfl (by rw [z]; linarith) (by ring)).1⟩

/-- For all large numbers of quanta there is such a universe. -/
theorem strong_there (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {ω a : ℝ} (w0 : ω ≠ 0) (a0 : a ≠ 0) : ∃ N₁ : ℕ, ∀ N : κ → ℕ, N₁ ≤ N k → N₁ ≤ N l → Atomthere f k l ω a N :=
  have z : ∀ E : ℝ, E - energy f ((0 : κ →₀ ℕ).erase l) = E := fun E => by rw [Finsupp.erase_zero, show energy f 0 = 0 from Finsupp.sum_zero_index, sub_zero]
  Exists.elim (Nothingtuned.always (ω := ω) (a := a) (σ := 1 / 2) fl w0 a0 (by norm_num) (by norm_num)) fun _ ⟨_, h⟩ => Exists.elim h fun _ al =>
  Exists.elim (al (κ := κ) (T := 0) (ε := 1) le_rfl one_pos) fun _ h => Exists.elim h fun N₁ ⟨K0, al⟩ =>
  Exists.elim (Nothingtuned.state_there (f := f) (l := l) fl ω a) fun N₂ states =>
  Exists.elim (Nothingtuned.sharp_enough (σ := 1 / 2) ω a fl (by norm_num) (by norm_num) (δ := 1 / 10) (by norm_num)) fun N₃ sharp =>
  ⟨max N₁ (max N₂ N₃), fun N bk bl =>
    have b1 : N₁ ≤ N l := (le_max_left _ _).trans bl
    have b2 : N₂ ≤ N l := (le_max_left _ _).trans ((le_max_right _ _).trans bl)
    have b3 : N₃ ≤ N l := (le_max_right _ _).trans ((le_max_right _ _).trans bl)
    Exists.elim (states N b2) fun _ h => Exists.elim h fun _ h => Exists.elim h fun E ⟨hU', one, rest, only_l', lo, hi, F0⟩ =>
      strong_of kl K0 (al two rfl kl ((le_max_left _ _).trans bk) b1) hU' one rest only_l' lo hi F0 (z E) (by
        have s := sharp rfl b3 hU' one rest only_l' (by rw [z E]; linarith)
        rwa [z E] at s)⟩

/-- **There are such universes, for every large number of quanta.** The atom has any two different levels, the wave `l` has any frequency above zero, and the strength `a` of the interaction is any number except zero. The numbers `c > 0` and `T` depend only on these. For all large numbers of quanta there is a closed universe in one state that never changes, in which the atom is entangled with the rest and changes in the histories, both by at least `c` (`Tied`). The wave `k` has the frequency `2` of the size. A small constant energy `e` is set to fit. -/
theorem there_is (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {ω a : ℝ} (w0 : ω ≠ 0) (a0 : a ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 0 < T ∧ ∃ N₁ : ℕ, ∀ N : κ → ℕ, N₁ ≤ N k → N₁ ≤ N l →
    ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (Φ : Field κ (Field Unit Two)), |e| ≤ 1 ∧ Tied f k l (Oneatom.beats e ω) (flip a) N T c U Φ :=
  have := Evenatom.two_fin
  Exists.elim (facts kl fl ((ω : ℂ) • upper) (flip a) (Notstill.atom_leaves (Finset.mem_singleton_self l) (fun _ hj _ => Finset.mem_singleton.mp hj) w0 a0 rfl)) fun c ⟨c0, h⟩ => Exists.elim h fun T ⟨T0, h⟩ => Exists.elim h fun N₀ know =>
  Exists.elim (strong_there kl two fl w0 a0) fun N₁ states =>
    ⟨c, c0, T, T0, max N₀ N₁, fun N bk bl => Exists.elim (states N ((le_max_right _ _).trans bk) ((le_max_right _ _).trans bl)) fun e h => Exists.elim h fun U h => Exists.elim h fun Φ ⟨small, s⟩ =>
      ⟨e, U, Φ, small, know _ U N Φ (atom_alone e ω) ((le_max_left _ _).trans bl) s⟩⟩

end atom

#print axioms mean_near
#print axioms one_wave
#print axioms facts
#print axioms world_strong
#print axioms strong_world
#print axioms atom_alone
#print axioms strong_of
#print axioms strong_there
#print axioms there_is
end Tieduniverse
