import Notalone
import Ownfiner

namespace Notstill
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Populated (sizes does)
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip)
open Standstill Restless Onlyeven Samepitch Everystate Alwaysmoves Notalone

section matter
variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {s : Finset κ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q]

/-- `R` is a law of the matter alone with the energy `h`, up to a constant energy `e`, and it does nothing at the time zero. -/
def Alone (h : Q →L[ℂ] Q) (R : ℝ → Q ≃ₗᵢ[ℂ] Q) : Prop := (∃ e : ℝ, Behind R ((e : ℂ) • 1 + h)) ∧ ∀ v, R 0 v = v

omit [CompleteSpace Q] [FiniteDimensional ℂ Q] in
/-- A constant energy does nothing to the quantities of the matter. -/
theorem constant (e : ℂ) (h B : Q →L[ℂ] Q) : acts (e • 1 + h) B = acts h B := by
  rw [acts, acts, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

theorem alone_rate {h : Q →L[ℂ] Q} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (ok : Alone h P) (B : Q →L[ℂ] Q) : Rate P B (Complex.I • acts h B) := by
  obtain ⟨⟨e, b⟩, _⟩ := ok
  rw [← constant e h B]
  exact rate_of b.self b.moves B

omit [FiniteDimensional ℂ Q] in
theorem alone_cont {h : Q →L[ℂ] Q} {P : ℝ → Q ≃ₗᵢ[ℂ] Q} (ok : Alone h P) (v : Q) : Continuous fun t => P t v := ok.1.elim fun _ b => b.cont v

/-- `R` is a law of the size of the universe and the matter without the light. -/
def Sized (h : Q →L[ℂ] Q) (R : ℝ → Field Unit Q ≃ₗᵢ[ℂ] Field Unit Q) : Prop := ∃ P, Alone h P ∧ R = sizes P

omit [DecidableEq κ] in
/-- Every history can be divided until the matter has a state of its own, for a box (`Ownfiner.finer_box`). -/
theorem box_finer (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) : Finer f s (fun B => B) a (Alone h) := fun T ε T0 e0 => by
  obtain ⟨ε₁, p, all⟩ := Ownfiner.finer_box (κ := κ) (Q := Q) T0 (Finset.sum_nonneg fun k (_ : k ∈ s) => norm_nonneg (a k)) e0
  refine ⟨ε₁, p, fun R U N Φ J _ χ w ρ ok hU m => ?_⟩
  obtain ⟨I, i, χ', q, own, sum, _⟩ := all R (alone_cont ok) f U a N s Φ J χ w ρ le_rfl hU m
  exact ⟨I, i, χ', q, own, sum⟩

omit [DecidableEq κ] in
/-- The same for a closed universe (`Ownfiner.finer`). -/
theorem universe_finer (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) : Finer f s (fun B => beside (κ := Unit) B) a (Sized h) := fun T ε T0 e0 => by
  obtain ⟨ε₁, p, all⟩ := Ownfiner.finer (κ := κ) (Q := Q) T0 (Finset.sum_nonneg fun k (_ : k ∈ s) => norm_nonneg (a k)) e0
  refine ⟨ε₁, p, ?_⟩
  rintro _ U N Φ J _ χ w ρ ⟨P, ok, rfl⟩ hU m
  obtain ⟨I, i, χ', q, own, sum, _⟩ := all P (alone_cont ok) f U a N s Φ J χ w ρ le_rfl hU m
  exact ⟨I, i, χ', q, own, sum⟩

/-- **In every unchanging state of light and matter in a box, matter in strong light changes.** The matter has finitely many levels and the energy `h`, up to a constant (`Alone`), and acts on finitely many waves. No light of the frequency of the wave `i` leaves a state of the matter alone (`bright`). Then there is a number `c > 0` that depends only on the matter, its interaction and the frequencies, with this property. Take any error `δ`, and any state that never changes, in which the strength is counted up to enough quanta `N k`. Then there are histories of this state in which the matter has a state of its own and obeys Schrödinger's equation in a classical wave, and something about the matter changes in them by at least `c` times the mean amplitude of the wave `i`, up to `δ` (`Changes`). -/
theorem box_changes (pos : ∀ k ∈ s, 0 < f k) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (bright : Bright h a s f (f i)) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q) (N : κ → ℕ) (Φ : Field κ Q),
    Alone h P → (Evolves (law f P) U fun _ => glow a N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Changes f P U (fun B => B) a N s Φ T δ c i := by
  obtain ⟨γ, sp⟩ := spaced_there s pos
  exact engine sp h a hi bright inside_self (fun _ ok => alone_cont ok) (fun _ ok => ok.2) (fun _ ok => alone_rate ok) (box_finer h a)

/-- **The same in every unchanging state of a closed universe** with light, matter and a size. -/
theorem universe_changes (pos : ∀ k ∈ s, 0 < f k) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (bright : Bright h a s f (f i)) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (N : κ → ℕ) (Φ : Field κ (Field Unit Q)),
    Alone h P → (Evolves (law f (sizes P)) U fun _ => glow (does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Changes f (sizes P) U (fun B => beside B) a N s Φ T δ c i := by
  obtain ⟨γ, sp⟩ := spaced_there s pos
  obtain ⟨c, c0, all⟩ := engine (W := Field Unit Q) sp h a hi bright inside_beside (Allowed := Sized h) (fun _ ⟨P, ok, e⟩ => by rw [e]; exact Lawstands.field_cont (alone_cont ok)) (fun _ ⟨P, ok, e⟩ => by rw [e]; exact law_start ok.2) (fun _ ⟨P, ok, e⟩ B => by rw [e]; exact rate_beside (alone_rate ok B)) (universe_finer h a)
  refine ⟨c, c0, fun δ δ0 => ?_⟩
  obtain ⟨T, T0, N₀, all⟩ := all δ δ0
  exact ⟨T, T0, N₀, fun P U N Φ ok => all (sizes P) U N Φ ⟨P, ok, rfl⟩⟩

/-- **Matter in strong light has no state of its own, as long as the whole never changes**, for matter and light in a box. For every state `p`, the root of the chance that the matter is not found in `p` is at least `c` times the mean amplitude of the wave `i`, up to `δ`. This is about the unchanging state itself, not about its histories. -/
theorem box_tied (pos : ∀ k ∈ s, 0 < f k) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (bright : Bright h a s f (f i)) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q) (N : κ → ℕ) (Φ : Field κ Q),
    Alone h P → (Evolves (law f P) U fun _ => glow a N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∀ p : Q, ‖p‖ = 1 → c * (⟪Φ, dim i (N i) Φ⟫_ℂ).re - δ ≤ ‖other (fun B => beside (κ := κ) B) p Φ‖ := by
  obtain ⟨c, c0, all⟩ := box_changes pos h a hi bright
  refine ⟨c / 6, by positivity, fun δ d0 d1 => ?_⟩
  obtain ⟨T, _, N₀, all⟩ := all (δ ^ 2 / 8) (by positivity)
  exact ⟨N₀, fun P U N Φ ok hU one rest big p hp => no_state inside_self d0 d1 (all P U N Φ ok hU one rest big) hp⟩

/-- The same in a closed universe with light, matter and a size. -/
theorem universe_tied (pos : ∀ k ∈ s, 0 < f k) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (bright : Bright h a s f (f i)) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N₀ : ℕ, ∀ (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (N : κ → ℕ) (Φ : Field κ (Field Unit Q)),
    Alone h P → (Evolves (law f (sizes P)) U fun _ => glow (does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∀ p : Q, ‖p‖ = 1 → c * (⟪Φ, dim i (N i) Φ⟫_ℂ).re - δ ≤ ‖other (fun B => beside (κ := κ) (beside (κ := Unit) B)) p Φ‖ := by
  obtain ⟨c, c0, all⟩ := universe_changes pos h a hi bright
  refine ⟨c / 6, by positivity, fun δ d0 d1 => ?_⟩
  obtain ⟨T, _, N₀, all⟩ := all (δ ^ 2 / 8) (by positivity)
  exact ⟨N₀, fun P U N Φ ok hU one rest big p hp => no_state inside_beside d0 d1 (all P U N Φ ok hU one rest big) hp⟩

end matter

section atom
variable {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {s : Finset κ}

omit [Countable κ] [DecidableEq κ] in
/-- Light leaves no state of an atom with two different levels alone. -/
theorem atom_leaves {a : κ → Two →L[ℂ] Two} {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {ω b : ℝ} (w0 : ω ≠ 0) (b0 : b ≠ 0) (ai : a i = flip b) : Bright ((ω : ℂ) • upper) a s f (f i) := by
  have h := Atomalways.atom_bright (f := f) hi single 0 w0 b0 ai
  rwa [zero_smul, zero_add] at h

/-- **An atom with two different levels in strong light always changes**, in every unchanging state of a closed universe, and it has no state of its own in the state as a whole. It acts on the wave `i` with the full interaction `flip b`, and no other wave that it acts on has the same frequency. What it does with the other waves does not matter. -/
theorem atom_universe (pos : ∀ k ∈ s, 0 < f k) (a : κ → Two →L[ℂ] Two) {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {ω b : ℝ} (w0 : ω ≠ 0) (b0 : b ≠ 0) (ai : a i = flip b) :
    (∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ℝ → Two ≃ₗᵢ[ℂ] Two) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (N : κ → ℕ) (Φ : Field κ (Field Unit Two)),
      Alone ((ω : ℂ) • upper) P → (Evolves (law f (sizes P)) U fun _ => glow (does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → Changes f (sizes P) U (fun B => beside B) a N s Φ T δ c i) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ N₀ : ℕ, ∀ (P : ℝ → Two ≃ₗᵢ[ℂ] Two) (U : ℝ → Field κ (Field Unit Two) ≃ₗᵢ[ℂ] Field κ (Field Unit Two)) (N : κ → ℕ) (Φ : Field κ (Field Unit Two)),
      Alone ((ω : ℂ) • upper) P → (Evolves (law f (sizes P)) U fun _ => glow (does a) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) → ∀ p : Two, ‖p‖ = 1 → c * (⟪Φ, dim i (N i) Φ⟫_ℂ).re - δ ≤ ‖other (fun B => beside (κ := κ) (beside (κ := Unit) B)) p Φ‖ :=
  have := Evenatom.two_fin
  have bright := atom_leaves hi single w0 b0 ai
  ⟨universe_changes pos _ a hi bright, universe_tied pos _ a hi bright⟩

end atom

#print axioms constant
#print axioms alone_rate
#print axioms alone_cont
#print axioms box_finer
#print axioms universe_finer
#print axioms box_changes
#print axioms universe_changes
#print axioms box_tied
#print axioms universe_tied
#print axioms atom_leaves
#print axioms atom_universe
end Notstill
