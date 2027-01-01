import Commontime
import Strongstate

/- **Several bodies in a closed universe change in one common time.** `Commontime` is about bodies and light in a box. Here the universe has a size as well (`sized`, `universe_time`). The last part shows that this is not empty. For any finite number of bodies with finitely many levels, on each of which the light acts and leaves no state alone, there is a closed universe with strong light in one state that never changes, in which each body is entangled with the rest and in whose histories all bodies change with the same wave (`together`). An example is two atoms with two levels each. They can be equal or different (`atoms_together`). If they are equal, the change can come only from asking the atoms separately. `Wholebody` treats all bodies as one. -/
namespace Sharedtime
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Populated (sizes does)
open Onestate (only_l)
open Anymatter (world floor)
open Tieduniverse (Strong)
open Standstill Restless Onlyeven Samepitch Everystate Anylight Ownmoves Bodylaw Eachbody Bodylight Askeach Notalone Commontime Strongstate Twobodies

variable {κ : Type*} [Countable κ] [DecidableEq κ] {β : Type} [Fintype β] [DecidableEq β] {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {h : ∀ b, Q b →L[ℂ] Q b} {a : ∀ b, κ → Q b →L[ℂ] Q b} {R : ℝ → W ≃ₗᵢ[ℂ] W} {g : κ → W →L[ℂ] W} {s : Finset κ} {f : κ → ℝ} {k l : κ}

/-- The quantity `X` of the body `b`, in a universe with a size. -/
noncomputable def placed (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (b : β) (X : Q b →L[ℂ] Q b) : Field Unit W →L[ℂ] Field Unit W := beside (E b X)

omit [Countable κ] [DecidableEq κ] [Fintype β] [DecidableEq β] in
/-- The size of the universe is one more thing that does not act on the bodies. -/
theorem sized (B : Bodies E P h a R g s) : Bodies (placed E) P h a (sizes R) (does g) s where
  inside b := (B.inside b).next
  apart b b' ne X Y := by
    show beside _ * beside _ = beside _ * beside _
    rw [← Populated.beside_mul, B.apart b b' ne X Y, Populated.beside_mul]
  free b t X z := law_beside (fun z => B.free b t X z) z
  energy := B.energy
  cont := Lawstands.field_cont B.cont
  begins := Alwaysmoves.law_start B.begins
  feels b k hk X := by
    show acts (beside (g k)) (beside (E b X)) = beside (E b (acts (a b k) X))
    rw [acts_beside, B.feels b k hk X]

/-- **The bodies change in one common time.** There are histories `χ j` that show together, for each quantity of a single body, what the state `Φ` of light, bodies and other things shows. In the history `j` the wave has the phases `w j` and the amplitudes `ρ j` for all bodies, and each body `b` has the state `q j b` of its own. The light in the histories is the light in `Φ` (`Askeach.Common`). Take a body in which light with the frequency of the wave `i` leaves no state alone, unless it has no force on this body (`Anylight.Wakes`). It changes in every selection `S` of the histories: some quantity of it with a size of at most one changes by more than `c b` times the strength with which this light acts on the body in them. All of this holds up to `δ` and up to the time `T`. -/
def Shares {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T δ : ℝ) (c : β → ℝ) (i : κ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b), Common f R U g E a N s Φ T δ χ w ρ q ∧
    ∀ b, Wakes (h b) (a b) s f (f i) → ∀ S : Finset J, ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c b * ∑ j ∈ S, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside (E b X)) t

variable [∀ b, FiniteDimensional ℂ (Q b)]

omit [Countable κ] [DecidableEq κ] [CompleteSpace W] in
theorem does_small {G : ℝ} (hG : ∑ k ∈ s, ‖g k‖ ≤ G) : ∑ k ∈ s, ‖does g k‖ ≤ G := (Finset.sum_le_sum fun k _ => Atomlight.beside_norm (κ := Unit) (g k)).trans hG

/-- **In every unchanging state of a closed universe, all bodies in strong light change in one common time.** This is `Commontime.one_time` for a universe with light, a size and the bodies. The numbers `c b` and `N₀` do not depend on the state. -/
theorem universe_time (pos : ∀ k ∈ s, 0 < f k) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (N : κ → ℕ) (Φ : Field κ (Field Unit W)),
      Bodies E P h a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f (sizes R)) U fun _ => glow (does g) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      Shares (placed E) h a f (sizes R) U (does g) N s Φ T δ c i := by
  obtain ⟨c, c0, all⟩ := one_time (W := Field Unit W) pos h a hi G0 aG
  refine ⟨c, c0, fun δ δ0 T₀ => ?_⟩
  obtain ⟨T, h1, h2, N₀, all⟩ := all δ δ0 T₀
  exact ⟨T, h1, h2, N₀, fun E P R g U N Φ B hG hU one rest big => all _ P _ _ U N Φ (sized B) (does_small hG) hU one rest big⟩

/-- **In the unchanging state of a closed universe, a body on which light acts has no state of its own** (`Commontime.no_body_state`). -/
theorem universe_no_state (pos : ∀ k ∈ s, 0 < f k) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (N : κ → ℕ) (Φ : Field κ (Field Unit W)),
      Bodies E P h a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f (sizes R)) U fun _ => glow (does g) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∀ b, Wakes (h b) (a b) s f (f i) → ∀ p : Q b, ‖p‖ = 1 → c b * intensity (placed E b) (a b) N s f (f i) Φ - δ ≤ ‖other (fun X => beside (κ := κ) (placed E b X)) p Φ‖ := by
  obtain ⟨c, c0, all⟩ := no_body_state (W := Field Unit W) pos h a hi G0 aG
  refine ⟨c, c0, fun δ δ0 => ?_⟩
  obtain ⟨N₀, all⟩ := all δ δ0
  exact ⟨N₀, fun E P R g U N Φ B hG hU one rest big => all _ P _ _ U N Φ (sized B) (does_small hG) hU one rest big⟩

/-- **In the unchanging state of a closed universe, the same with the strength of the wave**, if the bodies act on one wave of this frequency only (`Commontime.one_wave_state`). -/
theorem universe_one_wave (pos : ∀ k ∈ s, 0 < f k) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (N : κ → ℕ) (Φ : Field κ (Field Unit W)),
      Bodies E P h a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f (sizes R)) U fun _ => glow (does g) N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∀ b, Wakes (h b) (a b) s f (f i) → ∀ p : Q b, ‖p‖ = 1 → c b * (‖a b i‖ * (⟪Φ, dim i (N i) Φ⟫_ℂ).re) - δ ≤ ‖other (fun X => beside (κ := κ) (placed E b X)) p Φ‖ := by
  obtain ⟨c, c0, all⟩ := one_wave_state (W := Field Unit W) pos h a hi single G0 aG
  refine ⟨c, c0, fun δ δ0 => ?_⟩
  obtain ⟨N₀, all⟩ := all δ δ0
  exact ⟨N₀, fun E P R g U N Φ B hG hU one rest big => all _ P _ _ U N Φ (sized B) (does_small hG) hU one rest big⟩

/-! ### Such universes exist -/

omit [Countable κ] [DecidableEq κ] [DecidableEq β] in
/-- The bodies side by side, with the sum of their energies, a constant energy `e`, and the sum of their interactions with the light. -/
theorem side_by_side (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (hP : ∀ b, Lone (h b) (P b)) (hR : Lone (∑ b, E b (h b)) R) (a : ∀ b, κ → Q b →L[ℂ] Q b) (s : Finset κ) (e : ℝ) :
    Bodies E P h a (later e R) (fun k => ∑ b, E b (a b k)) s where
  inside := hE
  apart := apart
  free b t X z := by
    have k := own_law (hE b) (P := fun _ => LinearIsometryEquiv.refl ℂ (Q b)) (R := fun _ => LinearIsometryEquiv.refl ℂ W) (fun _ _ _ => rfl) hR (hP b) (fun _ X => only_own hE apart h b X) t X z
    rw [later_at, later_at, map_smul, k]
  energy b := ⟨(hP b).good.1, (hP b).sym 0, law_back (hP b)⟩
  cont := later_cont hR.good.1 e
  begins v := by rw [later_at, hR.start, mul_zero, show turn 0 = 1 by simp [turn], one_smul]; rfl
  feels b k _ X := only_own hE apart (fun b => a b k) b X

/-- **A closed universe in one state that never changes, in which all bodies change in one common time.** The body `b` has the energy `h b` and acts on the wave `l` by `A b`. Its quantities are placed in the whole by `E b`. The bodies together have the law `R`. The state `Φ` never changes, and the wave `l` has at least one half of the largest strength in it (`Strong`). No body has a state of its own in `Φ`: for each body and each state `p` of it, the root of the chance not to find the body in `p` is at least `c`. There are histories of `Φ` up to the time `T`, with an error of at most `δ`, in which every body has a state of its own and all bodies follow the same wave (`Common`). In them something about every body changes by more than `c`. -/
def Together (f : κ → ℝ) (k l : κ) (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (A : ∀ b, Q b →L[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (N : κ → ℕ) (T δ c : ℝ) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (Φ : Field κ (Field Unit W)) : Prop :=
  Strong f k l R (∑ b, E b (A b)) N U Φ ∧
    (∀ b, ∀ p : Q b, ‖p‖ = 1 → c ≤ ‖other (fun X => beside (κ := κ) (placed E b X)) p Φ‖) ∧
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ (Field Unit W)) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b), Common f (sizes R) U (does fun _ => ∑ b, E b (A b)) (placed E) (fun b _ => A b) N {l} Φ T δ χ w ρ q ∧
      ∀ b, ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c < change U χ Finset.univ (beside (placed E b X)) t

omit [∀ b, FiniteDimensional ℂ (Q b)] [Countable κ] [DecidableEq κ] [DecidableEq β] in
theorem force (hE : ∀ b, Inside (E b)) (A : ∀ b, Q b →L[ℂ] Q b) (l : κ) : ∑ _k ∈ ({l} : Finset κ), ‖∑ b, E b (A b)‖ ≤ ∑ b, ‖A b‖ := by
  rw [Finset.sum_singleton]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (hE b).small (A b))

theorem enough_left {m c S : ℝ} (m0 : 0 ≤ m) (le : m ≤ c) (big : 1 / 2 ≤ S) : m / 8 ≤ c * S - m / 8 := by
  nlinarith [mul_le_mul le big (by norm_num) (m0.trans le)]

omit [DecidableEq κ] [∀ b, FiniteDimensional ℂ (Q b)] [Countable κ] [∀ b, CompleteSpace (Q b)] [Fintype β] [DecidableEq β] in
/-- With one wave, the strength of the light is the size of the interaction times the amplitude of the wave. -/
theorem might_total {J : Type} [Fintype J] {b : β} (A : Q b →L[ℂ] Q b) {ρ : J → κ → ℝ} {w : J → κ → ℂ} (ρ0 : ∀ j, 0 ≤ ρ j l) (w1 : ∀ j, ‖w j l‖ = 1) (p : J → ℝ) : ∑ j, might (fun _ : κ => A) {l} f (f l) (ρ j) (w j) * p j = ‖A‖ * ∑ j, ρ j l * p j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [might_one (fun _ : κ => A) (Finset.mem_singleton_self l) (fun k hk _ => Finset.mem_singleton.mp hk) (ρ0 j) (w1 j)]; ring

omit [DecidableEq β] in
theorem enough_moves {m S A δ : ℝ} {c : β → ℝ} (c0 : ∀ b, 0 < c b) (m0 : 0 ≤ m) (δ0 : 0 ≤ δ) {b : β} (le : m ≤ c b) (big : 1 / 2 ≤ S) (d2 : δ ≤ m / 8) (d3 : δ ≤ m / 8 / (∑ b, c b + 1)) (mean : |A - S| ≤ δ) : m / 8 ≤ c b * A - δ := by
  have S0 : 0 ≤ ∑ b, c b := Finset.sum_nonneg fun b _ => (c0 b).le
  have cS : c b ≤ ∑ b, c b + 1 := (Finset.single_le_sum (f := c) (fun b _ => (c0 b).le) (Finset.mem_univ b)).trans (by linarith)
  have d4 : c b * δ ≤ m / 8 := by
    have h1 : δ * (∑ b, c b + 1) ≤ m / 8 := (le_div_iff₀ (by linarith)).mp d3
    nlinarith [mul_le_mul_of_nonneg_right cS δ0]
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp mean).1 (c0 b).le
  have h3 := mul_le_mul le big (by norm_num) (c0 b).le
  rw [mul_neg, mul_sub] at h2
  linarith

/-- **What is said about every such universe with strong light.** The error `δ` can be as small as one likes, and the time can be as long as one likes. The amount `c` of the change does not depend on them. -/
theorem all_of_them (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (kl : k ≠ l) (fl : 0 < f l) (h A : ∀ b, Q b →L[ℂ] Q b) (wakes : ∀ b, Wakes (h b) (fun _ => A b) {l} f (f l)) (acts : ∀ b, A b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (e : ℝ) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (N : κ → ℕ) (Φ : Field κ (Field Unit W)),
      (∀ b, Lone (h b) (P b)) → Lone (∑ b, E b (h b)) R → N₀ ≤ N l → Strong f k l (later e R) (∑ b, E b (A b)) N U Φ → Together f k l E A (later e R) N T δ c U Φ := by
  have pos : ∀ j ∈ ({l} : Finset κ), 0 < f j := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact fl
  have G0 : 0 ≤ ∑ b, ‖A b‖ := Finset.sum_nonneg fun b _ => norm_nonneg _
  have aG : ∀ b, ∑ _k ∈ ({l} : Finset κ), ‖A b‖ ≤ ∑ b, ‖A b‖ := fun b => by
    rw [Finset.sum_singleton]
    exact Finset.single_le_sum (f := fun b => ‖A b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ b)
  obtain ⟨c, c0, ch⟩ := universe_time (W := W) pos h (fun b _ => A b) (Finset.mem_singleton_self l) G0 aG
  obtain ⟨c', c1, ti⟩ := universe_one_wave (W := W) pos h (fun b _ => A b) (Finset.mem_singleton_self l) (fun j hj _ => Finset.mem_singleton.mp hj) G0 aG
  have A0 : ∀ b, 0 < ‖A b‖ := fun b => norm_pos_iff.mpr (acts b)
  have c2 : ∀ b, 0 < c b * ‖A b‖ := fun b => mul_pos (c0 b) (A0 b)
  have c3 : ∀ b, 0 < c' b * ‖A b‖ := fun b => mul_pos (c1 b) (A0 b)
  obtain ⟨d, d0, -, dc⟩ := low c2 one_pos
  obtain ⟨d', d1, -, dc'⟩ := low c3 one_pos
  set m := min d d' with hm
  have m0 : 0 < m := lt_min d0 d1
  have m1 : ∀ b, m ≤ c b * ‖A b‖ := fun b => (min_le_left _ _).trans (dc b)
  have m2 : ∀ b, m ≤ c' b * ‖A b‖ := fun b => (min_le_right _ _).trans (dc' b)
  have S1 : 0 < ∑ b, c b * ‖A b‖ + 1 := by linarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => (c2 b).le]
  refine ⟨m / 8, by positivity, fun δ δ0 T₀ => ?_⟩
  obtain ⟨x, x0, xδ, x1, x2⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ δ ∧ x ≤ m / 8 ∧ x ≤ m / 8 / (∑ b, c b * ‖A b‖ + 1) :=
    ⟨min δ (min (m / 8) (m / 8 / (∑ b, c b * ‖A b‖ + 1))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨T, T1, T0, N₀, ch⟩ := ch x x0 T₀
  obtain ⟨N₁, ti⟩ := ti (m / 8) (by positivity)
  refine ⟨T, T1, T0, max N₀ N₁, fun P R e U N Φ hP hR many strong => ⟨strong, ?_⟩⟩
  obtain ⟨hU, one, still, big⟩ := strong
  have never : ∀ t, ∃ p : ℂ, U t Φ = p • Φ := fun t => ⟨1, by rw [still t, one_smul]⟩
  have b0 : ∀ j ∈ ({l} : Finset κ), N₀ ≤ N j := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact (le_max_left _ _).trans many
  have b1 : ∀ j ∈ ({l} : Finset κ), N₁ ≤ N j := fun j hj => by rw [Finset.mem_singleton.mp hj]; exact (le_max_right _ _).trans many
  have hU₁ := Tieduniverse.one_wave kl hU
  have B := side_by_side hE apart hP hR (fun b (_ : κ) => A b) {l} e
  refine ⟨fun b p hp => ?_, ?_⟩
  · refine le_trans ?_ (ti E P (later e R) (fun _ => ∑ b, E b (A b)) U N Φ B (force hE A l) hU₁ one never b1 b (wakes b) p hp)
    rw [← mul_assoc]
    exact enough_left m0.le (m2 b) big
  · obtain ⟨J, y, χ, w, ρ, q, C, more⟩ := ch E P (later e R) (fun _ => ∑ b, E b (A b)) U N Φ B (force hE A l) hU₁ one never b0
    refine ⟨J, y, χ, w, ρ, q, C.weaker x0.le xδ, fun b => ?_⟩
    obtain ⟨X, h1, t, t0, tT, more⟩ := more b (wakes b) Finset.univ
    rw [might_total (A b) (fun j => (C.waves.strengths j l).1) (fun j => C.waves.phases j l), ← mul_assoc] at more
    exact ⟨X, h1, t, t0, tT, (enough_moves c2 m0.le x0.le (m1 b) big x1 x2 (C.strong l (Finset.mem_singleton_self l))).trans_lt more⟩

/-- **There are such universes, for any finite number of bodies.** The bodies have finitely many levels, any energies `h b`, and any interactions `A b` with the wave `l`. The light acts on each body and leaves none of its states alone (`wakes`, `acts`). Then there is a number `c > 0` that depends only on the bodies and the frequencies. Take any error `δ` and any time `T₀`. There is a time `T ≥ T₀` with this property. For all large numbers of quanta there is a closed universe in one state that never changes, in which no body has a state of its own, and in whose histories all bodies change by more than `c` with the same wave (`Together`). A constant energy `e` of at most one is set to fit. The wave `k` has the frequency `2` of the size. -/
theorem together [FiniteDimensional ℂ W] [Nontrivial W] (hE : ∀ b, Inside (E b)) (apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X) (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {h : ∀ b, Q b →L[ℂ] Q b} (sym : ∀ b, adjoint (h b) = h b) (A : ∀ b, Q b →L[ℂ] Q b) (wakes : ∀ b, Wakes (h b) (fun _ => A b) {l} f (f l)) (acts : ∀ b, A b ≠ 0) :
    ∃ (R : ℝ → W ≃ₗᵢ[ℂ] W) (c : ℝ), Lone (∑ b, E b (h b)) R ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ N : κ → ℕ, N₀ ≤ N l →
      ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit W) ≃ₗᵢ[ℂ] Field κ (Field Unit W)) (Φ : Field κ (Field Unit W)), |e| ≤ 1 ∧ Together f k l E A (later e R) N T δ c U Φ := by
  choose P hP _ using fun b => law_there (sym b)
  have symH : adjoint (∑ b, E b (h b)) = ∑ b, E b (h b) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← (hE b).star, sym]
  obtain ⟨R, hR, _⟩ := law_there symH
  obtain ⟨c, c0, all⟩ := all_of_them hE apart kl fl h A wakes acts
  obtain ⟨N₁, there⟩ := strong_there hR (∑ b, E b (A b)) kl two fl (K := 1) one_ne_zero
  refine ⟨R, c, hR, c0, fun δ δ0 T₀ => ?_⟩
  obtain ⟨T, T1, T0, N₀, all⟩ := all δ δ0 T₀
  refine ⟨T, T1, T0, max N₀ N₁, fun N big => ?_⟩
  obtain ⟨e, U, M, Ψ, small, strong⟩ := there N ((le_max_right _ _).trans big)
  exact ⟨e, U, _, small, all P R e U N _ hP hR ((le_max_left _ _).trans big) strong⟩

/-- **Two atoms, equal or different.** Each atom has two levels with the distance `ω b`, and it acts on the wave `l` with the strength `r b`. All these numbers can be any numbers except zero, and the two atoms can be equal. Then there are closed universes in one state that never changes, in whose histories each of the atoms changes with the wave that both have in common (`Together`). The atoms are asked for their states separately. For different atoms `Wholebody.different_atoms` does without this. -/
theorem atoms_together (kl : k ≠ l) (two : f k = 2) (fl : 0 < f l) {ω r : Bool → ℝ} (w0 : ∀ b, ω b ≠ 0) (r0 : ∀ b, r b ≠ 0) :
    ∃ (R : ℝ → Pair Bool ≃ₗᵢ[ℂ] Pair Bool) (c : ℝ), Lone (∑ b, place b (gap (ω b))) R ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ N : κ → ℕ, N₀ ≤ N l →
      ∃ (e : ℝ) (U : ℝ → Field κ (Field Unit (Pair Bool)) ≃ₗᵢ[ℂ] Field κ (Field Unit (Pair Bool))) (Φ : Field κ (Field Unit (Pair Bool))), |e| ≤ 1 ∧ Together (Q := fun _ : Bool => Twobodies.One Bool) f k l (place (n := Bool)) (fun b => turnover (r b)) (later e R) N T δ c U Φ :=
  together (Q := fun _ : Bool => Twobodies.One Bool) (E := place (n := Bool)) inside_place place_apart kl two fl (fun b => gap_sym (ω b)) (fun b => turnover (r b)) (fun b => atom_wakes (w0 b) (fun _ _ => turnover_cross (r b)) (f l)) fun b z => r0 b (turnover_zero z)

#print axioms sized
#print axioms does_small
#print axioms universe_time
#print axioms universe_no_state
#print axioms universe_one_wave
#print axioms side_by_side
#print axioms force
#print axioms enough_left
#print axioms might_total
#print axioms enough_moves
#print axioms all_of_them
#print axioms together
#print axioms atoms_together
end Sharedtime
