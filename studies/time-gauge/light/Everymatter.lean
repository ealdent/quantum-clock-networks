import Mattermoves
import Nothingtuned

/- **Every kind of matter moves in a closed universe with one strong wave.** `Allmatter` and `Mattermoves` say that any matter with finitely many levels is tied to a strong wave, unless one of its states is left alone by everything (`Alone`). `Nothingtuned` says that whatever is tied to a wave moves in the histories of a closed universe. This file puts the two together. -/
namespace Everymatter
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_norm)
open Inlight (Evolves)
open Stored (same at_smul)
open Waveclocks (Field law beside energy take hand)
open Truecounts (dim)
open Truelight (glow)
open Populated (sizes does shown)
open Onestate (only_l glow_pair)
open Anymatter (world floor Goes)
open Nothingtuned (tie any_moves)
open Allmatter (Alone)

section any
variable {κ : Type*} [Countable κ] {f : κ → ℝ} {k l : κ} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

omit [Countable κ] [CompleteSpace Q] in
theorem pair_small [DecidableEq κ] (kl : k ≠ l) (g : Q →L[ℂ] Q) : ∑ j ∈ {k, l}, ‖only_l g l j‖ ≤ ‖g‖ := by
  rw [Finset.sum_pair kl, only_l, only_l, if_neg kl, if_pos rfl, norm_zero, zero_add]

/-- The strength of a strong wave is as sharp as one likes. -/
theorem sharp_enough {h g : Q →L[ℂ] Q} {f₀ σ : ℝ} (f0 : 0 < f₀) (s0 : 0 < σ) (s1 : σ ≤ 1) {δ : ℝ} (δ0 : 0 < δ) : ∃ N₁ : ℕ, ∀ {κ : Type*} [Countable κ] {f : κ → ℝ} {l : κ} {N : κ → ℕ} {R : ℝ → Q ≃ₗᵢ[ℂ] Q} {U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} {Ψ : Field κ Q} {n₀ : κ →₀ ℕ} {E : ℝ},
    f l = f₀ → N₁ ≤ N l → (∀ w t, HasDerivAt (fun t => (R t).symm w) (Complex.I • (R t).symm (h w)) t) → Evolves (law f R) U' (fun _ => glow (fun _ => g) N {l}) → ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-E * t) • Ψ) → (∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = n₀ i) → f₀ * (σ * N l) ≤ E - energy f (n₀.erase l) →
    ‖dim l (N l) Ψ - ((√(min ((E - energy f (n₀.erase l)) / (f₀ * N l)) 1) : ℝ) : ℂ) • Ψ‖ ≤ δ := by
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((‖h‖ + 2 * ‖g‖) / (f₀ * √σ * δ))
  have r0 : 0 < √σ := Real.sqrt_pos.mpr s0
  refine ⟨N₃ + 1, fun {κ} _ {f l N R U' Ψ n₀ E} fl bl hh hU' one rest fixed hE => ?_⟩
  subst fl
  have Nl : N l ≠ 0 := by omega
  have Np : (0 : ℝ) < N l := by exact_mod_cast Nat.pos_of_ne_zero Nl
  refine (Mattermoves.sharp_strength hU' hh one rest fixed s0 s1 f0 Nl hE).trans ?_
  have big : (N₃ : ℝ) ≤ N l := by exact_mod_cast (by omega : N₃ ≤ N l)
  rw [div_le_iff₀ (by positivity)]
  have := (div_lt_iff₀ (by positivity)).mp (hN₃.trans_le big)
  linarith

/-- A constant energy `e` of the matter only adds to the energy of the state. -/
theorem shifted [DecidableEq κ] (kl : k ≠ l) {g : Q →L[ℂ] Q} {P P' : ℝ → Q ≃ₗᵢ[ℂ] Q} (cont : ∀ q, Continuous fun t => P t q) {e E : ℝ} (hP : ∀ t q, P' t q = turn (-e * t) • P t q) {N : κ → ℕ} {U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q} (hU' : Evolves (law f P) U' fun _ => glow (fun _ => g) N {l}) {Ψ : Field κ Q} (rest : ∀ t, U' t Ψ = turn (-E * t) • Ψ) :
    ∃ U'' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q, (Evolves (law f P') U'' fun _ => glow (only_l g l) N {k, l}) ∧ ∀ t, U'' t Ψ = turn (-(E + e) * t) • Ψ :=
  (Lawstands.true_law (f := f) (R := P') (fun q => by simp only [hP]; exact (Lawstands.turn_cont (-e)).smul (cont q)) (only_l g l) N {k, l}).imp fun U'' h => ⟨h.1, fun t => by
    have hV := h.1
    rw [glow_pair _ N kl] at hV
    exact Nothingtuned.adds hP hU' hV rest t⟩

end any

/-- **Some quantity `B` of the matter goes up and down in the histories of the universe.** The state of the universe is `world`, made from the state `Ψ` of matter and light. It is a mixture of histories in the sense of `Goes`: the light goes on, the size obeys Friedmann's equation, and the matter obeys Schrödinger's equation with the full force of the wave `l`, whose strength is `ρ`. The mean of `B` changes from the time zero to the time `t` by at least `c |sin (m f l t / 2)|`, added up over the histories and up to `ε`. -/
def Climbs {κ : Type*} [Countable κ] [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (f : κ → ℝ) (k l : κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g B : Q →L[ℂ] Q) (ρ : ℝ) (M K : ℕ) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Ψ : Field κ Q) (T c ε : ℝ) (m : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit Q)) (w : J → κ → ℂ), Goes f k {k, l} P (only_l g l) (fun i => if i = l then ρ else 0) (M + K) U (world floor k M K Ψ) T (2 * M + K + 1 / 2) ε χ w ∧
    ∀ t, 0 ≤ t → t ≤ T → c * |Real.sin (m * f l * t / 2)| - ε ≤ ∑ j, |shown (beside B) (U t (χ j)) - shown (beside B) (U 0 (χ j))|

/-- What is tied to the wave goes up and down. -/
theorem climbs {κ : Type*} [Countable κ] [DecidableEq κ] {f : κ → ℝ} {k l : κ} {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {P : ℝ → Q ≃ₗᵢ[ℂ] Q} {g B : Q →L[ℂ] Q} {ρ : ℝ} {M K : ℕ} {U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)} {Ψ : Field κ Q} {T c ε : ℝ} {m M₀ : ℕ} (sym : adjoint B = B) (small : ‖B‖ ≤ 1) (mM : m ≤ M₀) (h : c ≤ tie l m B Ψ) (H : Nothingtuned.Changes f k {k, l} P (only_l g l) (fun i => if i = l then ρ else 0) M K U Ψ T ε M₀) : Climbs f k l P g B ρ M K U Ψ T (2 * c) ε m :=
  H.imp fun J h1 => h1.imp fun i h2 => h2.imp fun χ h3 => h3.imp fun w H => ⟨H.1, fun t t0 tT => by
    have v := H.2 B sym small l (Finset.mem_insert_of_mem (Finset.mem_singleton_self l)) m mM t t0 tT
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * |Real.sin (m * f l * t / 2)| by positivity)
    linarith⟩

/-- **Each state of matter and light that never changes belongs to a universe in which the matter moves.** `U'` is the law of the matter and the light alone, with the full interaction `g` of the matter with the wave `l`. `Ψ` is any state of length one that this law only turns, with any energy `E`. All waves except `l` have fixed numbers of quanta `n₀`, and the wave `k` is empty. The energy that is left for the matter and the wave `l` is at least the share `σ` of the energy of `N l` quanta. `U` is the law of the universe with a size. In it the matter has the further constant energy `e`, and `E + e` is an even number `2 M`. So the constant `e` belongs to the energy of the state. Then the state `world` of the universe never changes, and some quantity `B` of the matter goes up and down in its histories (`Climbs`). -/
def Allstates {κ : Type*} [Countable κ] [DecidableEq κ] {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] (f : κ → ℝ) (k l : κ) (P : ℝ → Q ≃ₗᵢ[ℂ] Q) (g : Q →L[ℂ] Q) (σ : ℝ) (N : κ → ℕ) (T c ε : ℝ) (K M₀ : ℕ) : Prop :=
  ∀ (P' : ℝ → Q ≃ₗᵢ[ℂ] Q) (U' : ℝ → Field κ Q ≃ₗᵢ[ℂ] Field κ Q) (U : ℝ → Field κ (Field Unit Q) ≃ₗᵢ[ℂ] Field κ (Field Unit Q)) (Ψ : Field κ Q) (n₀ : κ →₀ ℕ) (E e : ℝ) (M : ℕ), (∀ t q, P' t q = turn (-e * t) • P t q) →
    Evolves (law f P) U' (fun _ => glow (fun _ => g) N {l}) → Evolves (law f (sizes P')) U (fun _ => glow (does (only_l g l)) N {k, l}) →
    ‖Ψ‖ = 1 → (∀ t, U' t Ψ = turn (-E * t) • Ψ) → (∀ n, Ψ n ≠ 0 → ∀ i, i ≠ l → n i = n₀ i) → n₀ k = 0 → f l * (σ * N l) ≤ E - energy f (n₀.erase l) → E + e = 2 * M →
    (∀ t, U t (world floor k M K Ψ) = world floor k M K Ψ) ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ M₀ ∧ ∃ B : Q →L[ℂ] Q, adjoint B = B ∧ ‖B‖ ≤ 1 ∧ Climbs f k l P' g B √(min ((E - energy f (n₀.erase l)) / (f l * N l)) 1) M K U Ψ T c ε m

/-- **In a closed universe every kind of matter moves in a strong wave, unless one of its states is left alone.** The matter has finitely many levels and the energy `h`, and it acts on the wave `l` through `g`. No state of the matter is left alone: `h`, `g` and the reverse of `g` have no common state that all three only multiply by a number (`Alone`). The frequency `f₀` of the wave is any number above zero, and `σ` is a share between zero and one. Then there are a number `c₀ > 0` and a number `M₀`, which depend only on `f₀`, `h`, `g` and `σ`. For every time `T` and every error `ε` there are numbers `K` and `N₁`, and if both waves are measured in units of at least `N₁` quanta, then `Allstates` holds: every state of matter and light that never changes, and that has at least the share `σ` of the energy of `N l` quanta in its wave, belongs to a closed universe that never changes and in whose histories the matter moves. -/
theorem every {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [FiniteDimensional ℂ Q] {h g : Q →L[ℂ] Q} {f₀ σ : ℝ} (f0 : 0 < f₀) (no : ¬ Alone h g) (s0 : 0 < σ) (s1 : σ ≤ 1) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, ∀ {κ : Type*} [Countable κ] [DecidableEq κ] {T ε : ℝ}, 0 ≤ T → 0 < ε → ∃ K N₁ : ℕ, K ≠ 0 ∧
    ∀ {f : κ → ℝ} {k l : κ} {N : κ → ℕ} {P : ℝ → Q ≃ₗᵢ[ℂ] Q}, f k = 2 → f l = f₀ → k ≠ l → N₁ ≤ N k → N₁ ≤ N l → (∀ q, Continuous fun t => P t q) → (∀ w t, HasDerivAt (fun t => (P t).symm w) (Complex.I • (P t).symm (h w)) t) → Allstates f k l P g σ N T c₀ ε K M₀ :=
  Exists.elim (Mattermoves.tied (h := h) (g := g) f0 no s0 s1) fun c ⟨c0, H⟩ => ⟨2 * c, by positivity, H.imp fun M₀ H => fun {κ} _ _ {T ε} T0 e0 =>
    Exists.elim H fun N₀ ties => Exists.elim (any_moves (κ := κ) (T := T) (a := ‖g‖) M₀ T0 (norm_nonneg g) e0) fun K hK => Exists.elim hK fun N₂ hN => Exists.elim hN fun δ ⟨K0, δ0, all⟩ => Exists.elim (sharp_enough (h := h) (g := g) f0 s0 s1 δ0) fun N₁ sharp =>
    ⟨K, max N₀ (max N₁ N₂), K0, fun {f k l N P} two fl kl bk bl cont hh P' U' U Ψ n₀ E e M hP hU' hU one rest fixed empty hE sum =>
      have b0 : N₀ ≤ N l := (le_max_left _ _).trans bl
      have b1 : N₁ ≤ N l := (le_max_left _ _).trans ((le_max_right _ _).trans bl)
      have b2 : N₂ ≤ N l := (le_max_right _ _).trans ((le_max_right _ _).trans bl)
      have b3 : N₂ ≤ N k := (le_max_right _ _).trans ((le_max_right _ _).trans bk)
      have hE' : f₀ * (σ * N l) ≤ E - energy f (n₀.erase l) := by rw [← fl]; exact hE
      Exists.elim (ties fl b0 hh hU' one rest fixed hE') fun m ⟨m1, mM, B, sym, small, tied⟩ =>
      Exists.elim (shifted (k := k) (e := e) kl cont hP hU' rest) fun U'' ⟨hU'', rest''⟩ =>
        have r : ∀ t, U'' t Ψ = turn (-(2 * M) * t) • Ψ := fun t => by rw [rest'', sum]
        have near' : ∀ j ∈ ({k, l} : Finset κ), j ≠ k → ‖dim j (N j) Ψ - ((if j = l then √(min ((E - energy f (n₀.erase l)) / (f l * N l)) 1) else 0 : ℝ) : ℂ) • Ψ‖ ≤ δ := Nothingtuned.in_pair (fun h => absurd rfl h) fun _ => by
          have q := sharp fl b1 hh hU' one rest fixed hE'
          rw [← fl] at q
          rwa [if_pos rfl]
        have b := all (Q := Q) (ρ := fun i => if i = l then √(min ((E - energy f (n₀.erase l)) / (f l * N l)) 1) else 0) two (Finset.mem_insert_self k {l}) (if_neg kl) (pair_small kl g) (Nothingtuned.in_pair b3 b2) hU'' hU one r (fun n hn => (fixed n hn k kl).trans empty) (if_neg kl) (Nothingtuned.one_strong (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (min_le_right _ _))) near'
        ⟨b.1, ⟨m, m1, mM, B, sym, small, climbs sym small mM (by rw [tie, ← Travels.hand_pow]; exact tied) b.2⟩⟩⟩⟩

#print axioms pair_small
#print axioms sharp_enough
#print axioms shifted
#print axioms climbs
#print axioms every
end Everymatter
