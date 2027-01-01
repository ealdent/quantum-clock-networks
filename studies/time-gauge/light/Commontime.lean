import Askeach
import Notalone

/- **All bodies in strong light change, in one common time.** Several bodies act on the same light and not on each other. Take any state of all of it that never changes. There is a mixture of histories with one classical wave each, in which every body has a state of its own, and which shows for each single body what the state shows. (The histories do not add up to the state. They are a mixture.) Each of these states obeys the Schrödinger equation of its body, and all of them with the same wave (`goes_on`). Take a body in which no state is left alone by light that acts on it (`Anylight.Wakes`). It changes in these histories by at least a fixed number times the strength with which the light acts on it, and in every selection of them (`one_time`). The light can have any number of waves of one frequency. What the bodies have in common is the wave of each history and the time. The quantity that changes, and the time at which it has changed, are found for each body and each selection.

The bodies are asked for their states separately, and this matters. Two equal atoms can be in a state of the pair to which common light does nothing (`Twobodies.odd`). The theorem holds for these atoms as well, but the change in the histories then comes only from asking the atoms separately. If no two states of all bodies together have the same energy, this is different: then all bodies together change as well, without being asked separately (`Wholebody.crowd_time`). In the unchanging state itself such a body has no state of its own if light acts on it (`no_body_state`). How strongly the light acts on a body is a property of the unchanging state too (`Bodylight.intensity`).

What the histories do not show: quantities of two bodies together. -/
namespace Commontime
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Friedmann (step step_at)
open Standstill Restless Onlyeven Samepitch Everystate Anylight Ownmoves Bodylaw Eachbody Bodylight Askeach Notalone

variable {κ : Type*} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] [∀ b, FiniteDimensional ℂ (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {h : ∀ b, Q b →L[ℂ] Q b} {a : ∀ b, κ → Q b →L[ℂ] Q b} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → ∀ b, Q b} {T ε : ℝ}

/-- **At every time each body has a state of its own, and all bodies follow the same wave.** In the history `j` let `m j b` be the law of the body `b` alone in the classical wave of this history: the phases are `w j` and the amplitudes `ρ j` for all bodies. Then at each time `t` up to `T` the histories are near states `y j` in which every body `b` is in the state `m j b t (q j b)`. The distance is at most `ε` in the mean square, for all these times. So a product of states stays a product. -/
theorem goes_on (B : Bodies E P h a R g s) (C : Common f R U g E a N s Φ T ε χ w ρ q) {m : J → ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} (hm : ∀ j b, Evolves (P b) (m j b) (drive (a b) (fun k => -f k) s fun k => ρ j k * w j k)) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    ∃ y : J → Field κ W, ∑ j, ‖U t (χ j) - y j‖ ^ 2 ≤ ε ^ 2 ∧ ∀ j b, beside (E b (step (m j b t (q j b)) (m j b t (q j b)))) (y j) = y j := by
  choose μ m' hμ hm' free using fun j => body_laws (f := f) B fun k => (ρ j k : ℂ) * w j k
  refine ⟨fun j => law f (μ j) t (χ j), C.follows t t0 tT μ hμ, fun j b => ?_⟩
  have F : Free (fun X => beside (κ := κ) (E b X)) (m' j b) (law f (μ j)) := fun t X z => law_beside (free j b t X) z
  rw [Lawstands.one_law (hm j b) (hm' j b)]
  exact keeps_state F ((C.has b).own j) t

omit [Countable κ] [∀ b, FiniteDimensional ℂ (Q b)] in
/-- The rates of the quantities of a body. -/
theorem body_rate [∀ b, FiniteDimensional ℂ (Q b)] (B : Bodies E P h a R g s) (b : β) (X : Q b →L[ℂ] Q b) : Rate R (E b X) (E b (Complex.I • acts (h b) X)) := fun t => by
  have r := rate_of (B.energy b).2.1 (B.energy b).2.2 X t
  rw [(B.free b).carried, show carried R (E b X) = fun t => E b (carried (P b) X t) from funext fun t => (B.free b).carried X t]
  exact through (B.inside b).add (B.inside b).smul (B.inside b).small r

/-- Finitely many positive numbers have a positive lower bound. -/
theorem low {β : Type} [Fintype β] {e : β → ℝ} (e0 : ∀ b, 0 < e b) {d : ℝ} (d0 : 0 < d) : ∃ x : ℝ, 0 < x ∧ x ≤ d ∧ ∀ b, x ≤ e b := by
  have S0 : 0 ≤ ∑ b, (e b)⁻¹ := Finset.sum_nonneg fun b _ => (inv_pos.mpr (e0 b)).le
  have d1 := inv_pos.mpr d0
  refine ⟨(d⁻¹ + ∑ b, (e b)⁻¹)⁻¹, by positivity, inv_le_of_inv_le₀ d0 (by linarith), fun b => inv_le_of_inv_le₀ (e0 b) ?_⟩
  have := Finset.single_le_sum (f := fun b => (e b)⁻¹) (fun b _ => (inv_pos.mpr (e0 b)).le) (Finset.mem_univ b)
  simp only at this
  linarith

/-- **In every unchanging state, all bodies in strong light change in one common time.** The light has finitely many waves that act, with positive frequencies. The bodies `b` have finitely many levels, the energies `h b` and the interactions `a b k` with the light. They do not act on each other (`Bodies`). Everything together acts on the light with a strength of at most `G`.

Then there is a number `c b > 0` for each body with the following property. Choose an error `δ` and a time `T₀`. There are a time `T ≥ T₀` and a number `N₀` such that every state `Φ` of light and bodies that never changes, with waves measured in units of at least `N₀` quanta, is matched by finitely many histories `χ j` (`Askeach.Common`). They are a mixture, they do not add up to `Φ`:

* each history has one classical wave, with one phase and one amplitude for each wave of the light, for all bodies;
* every body has a state of its own in each history, and it obeys its own Schrödinger equation with this wave (`goes_on`);
* for each quantity of a single body, the histories show together what `Φ` shows;
* the light in the histories is the light in `Φ`: it has the same mean amplitudes, and it acts as strongly on each body.

Take a body `b` in which light with the frequency of the wave `i` leaves no state alone, unless it has no force on this body at all (`Wakes`). Then for every selection `S` of the histories some quantity of this body with a size of at most one changes. It changes by more than `c b` times the strength with which this light acts on the body in these histories (`might`).

All of this holds up to `δ`. The errors do not depend on the state. -/
theorem one_time [Fintype β] [DecidableEq β] [DecidableEq κ] (pos : ∀ k ∈ s, 0 < f k) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Bodies E P h a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b), Common f R U g E a N s Φ T δ χ w ρ q ∧
        ∀ b, Wakes (h b) (a b) s f (f i) → ∀ S : Finset J, ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c b * ∑ j ∈ S, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside (E b X)) t := by
  classical
  obtain ⟨γ, sp⟩ := spaced_there s pos
  -- one body at a time
  have each := fun (b : β) (wakes : Wakes (h b) (a b) s f (f i)) => body_moves_in (W := W) sp (h b) (a b) hi wakes G0 (aG b)
  refine ⟨fun b => if br : Wakes (h b) (a b) s f (f i) then (each b br).choose else 1, fun b => ?_, fun δ δ0 T₀ => ?_⟩
  · dsimp only
    split_ifs with br
    · exact (each b br).choose_spec.1
    · exact one_pos
  have times : ∀ b, ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ br : Wakes (h b) (a b) s f (f i), ∀ (E : (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q b),
      Inside E → Feels E (a b) g s → ∑ k ∈ s, ‖g k‖ ≤ G → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → (∀ B, Rate R (E B) (E (Complex.I • acts (h b) B))) → Waves f R U g N s T ε χ w ρ → Has E χ q →
        ∀ S : Finset J, ∃ B : Q b →L[ℂ] Q b, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ (each b br).choose * ∑ j ∈ S, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside (E B)) t := fun b => by
    by_cases br : Wakes (h b) (a b) s f (f i)
    · obtain ⟨T, ε, T0, ε0, all⟩ := (each b br).choose_spec.2 δ δ0
      exact ⟨T, ε, T0, ε0, fun _ => all⟩
    · exact ⟨1, 1, one_pos, one_pos, fun br' => absurd br' br⟩
  choose Tb εb T0 ε0 all using times
  obtain ⟨ε, e0, eδ, le⟩ := low ε0 δ0
  have ST : 0 ≤ ∑ b, Tb b := Finset.sum_nonneg fun b _ => (T0 b).le
  set T := max T₀ 1 + ∑ b, Tb b with hT
  have T1 : 1 ≤ T := (le_max_right T₀ 1).trans (by linarith)
  have T' : 0 ≤ T := by linarith
  have TT : T₀ ≤ T := (le_max_left T₀ 1).trans (by linarith)
  have Tle : ∀ b, Tb b ≤ T := fun b => by
    have := Finset.single_le_sum (f := Tb) (fun b _ => (T0 b).le) (Finset.mem_univ b)
    linarith [le_max_right T₀ 1]
  have p1 := Ownfiner.fine_pos T' G0 e0
  obtain ⟨y, η, y0, hy, n0, hη, he, hs⟩ := Ownfiner.fine_works T' G0 e0
  have G4 : 0 < 1 + 4 * G ^ 2 := by positivity
  set d := min (Ownfiner.fine T G ε) (ε / (1 + 4 * G ^ 2)) with hd
  have d0 : 0 < d := lt_min p1 (by positivity)
  have dl : d + 2 * G * (G * (2 * d)) ≤ ε := by
    have := (le_div_iff₀ G4).mp (min_le_right (Ownfiner.fine T G ε) (ε / (1 + 4 * G ^ 2)))
    rw [← hd] at this
    linarith
  obtain ⟨N₀, there⟩ := Howstrong.moving_strong (κ := κ) (W := W) T' G0 d0
  refine ⟨T, TT, by linarith, N₀, fun E P R g U N Φ B hG hU one rest big => ?_⟩
  obtain ⟨J, _, χ, w, ρ, mov, str, _, lit⟩ := there f R U g N s Φ hU one rest big hG
  obtain ⟨I, _, χ', q, C, -, -⟩ := divide B T' d0.le (min_le_left _ _) dl y0 hy n0 hη he hs hU hG aG mov str lit
  refine ⟨J × I, inferInstance, χ', fun x => w x.1, fun x => ρ x.1, q, C.weaker e0.le eδ, fun b br S => ?_⟩
  · obtain ⟨X, x1, t, t0, tT, more⟩ := all b br (E b) R U g N (J × I) inferInstance χ' _ _ (fun x => q x b) (B.inside b) (B.feels b) hG B.cont (fun x => (hU.start x).trans (Alwaysmoves.law_start B.begins x)) (body_rate B b) (C.waves.weaker (Tle b) e0.le (le b)) (C.has b) S
    refine ⟨X, x1, t, t0, tT.trans (Tle b), ?_⟩
    dsimp only
    rw [dif_pos br]
    exact more

omit [∀ b, FiniteDimensional ℂ (Q b)] in
/-- If a body is nearly in one state in the whole, hardly anything about it changes in the histories. -/
theorem change_small (hE : ∀ b, Inside (E b)) (C : Common f R U g E a N s Φ T ε χ w ρ q) {b : β} {p : Q b} (one : ‖p‖ = 1) {X : Q b →L[ℂ] Q b} (small : ‖X‖ ≤ 1) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) (e0 : 0 ≤ ε) :
    change U χ Finset.univ (beside (E b X)) t ≤ 6 * √(‖other (fun X => beside (κ := κ) (E b X)) p Φ‖ ^ 2 + 2 * ε) := by
  have hF := (hE b).next (κ := κ)
  set F := fun X : Q b →L[ℂ] Q b => beside (κ := κ) (E b X)
  set η := ‖other F p Φ‖ ^ 2 + 2 * ε with hη
  have two : ‖(1 : Q b →L[ℂ] Q b) - step p p‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [show ‖(1 : Q b →L[ℂ] Q b)‖ ≤ 1 from norm_id_le, Pushed.basis_small one one]
  have all : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖other F p (U t (χ j))‖ ^ 2 ≤ η := fun t t0 tT => by
    have k := (Complex.abs_re_le_norm _).trans (C.shows t t0 tT b (1 - step p p))
    rw [Complex.sub_re, Complex.re_sum] at k
    have e : ∑ j, ‖other F p (U t (χ j))‖ ^ 2 = ∑ j, (⟪U t (χ j), F (1 - step p p) (U t (χ j))⟫_ℂ).re := Finset.sum_congr rfl fun j _ => other_shows hF one _
    rw [e, hη, other_shows hF one]
    have := (abs_le.mp k).2
    have := mul_le_mul_of_nonneg_left two e0
    linarith
  have part : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖other F p (U t (χ j))‖ * ‖χ j‖ ≤ √η := fun t t0 tT => by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    rw [C.waves.chances, Real.sqrt_one, mul_one]
    exact Real.sqrt_le_sqrt (all t t0 tT)
  have each : ∀ j t, ‖mean U (χ j) (F X) t - ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪p, X p⟫_ℂ‖ ≤ 3 * (‖other F p (U t (χ j))‖ * ‖χ j‖) := fun j t => by
    have := near_state hF one small (U t (χ j))
    rwa [LinearIsometryEquiv.norm_map] at this
  calc change U χ Finset.univ (beside (E b X)) t ≤ ∑ j, (3 * (‖other F p (U t (χ j))‖ * ‖χ j‖) + 3 * (‖other F p (U 0 (χ j))‖ * ‖χ j‖)) := Finset.sum_le_sum fun j _ => by
        refine le_trans ?_ (add_le_add (each j t) (each j 0))
        rw [← norm_neg (mean U (χ j) (F X) 0 - _)]
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        congr 1; ring
    _ = 3 * ∑ j, ‖other F p (U t (χ j))‖ * ‖χ j‖ + 3 * ∑ j, ‖other F p (U 0 (χ j))‖ * ‖χ j‖ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 6 * √η := by linarith [part t t0 tT, part 0 le_rfl (t0.trans tT)]

/-- **The histories say how much a body is entangled with the rest.** This is the common part of `no_body_state` and `one_wave_state`. -/
theorem spread_out [Fintype β] [DecidableEq β] [DecidableEq κ] (pos : ∀ k ∈ s, 0 < f k) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∃ (T d : ℝ) (N₀ : ℕ), (∀ b, c b * ((G + 1) * d) ≤ δ) ∧ ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Bodies E P h a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b), Common f R U g E a N s Φ T d χ w ρ q ∧
        ∀ b, Wakes (h b) (a b) s f (f i) → ∀ p : Q b, ‖p‖ = 1 → c b * ∑ j, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ ≤ ‖other (fun X => beside (κ := κ) (E b X)) p Φ‖ := by
  obtain ⟨c, c0, all⟩ := one_time (W := W) pos h a hi G0 aG
  refine ⟨fun b => c b / 6, fun b => by have := c0 b; positivity, fun δ δ0 => ?_⟩
  have G1 : 0 < G + 1 := by linarith
  obtain ⟨z, z0, zle⟩ : ∃ z : ℝ, 0 < z ∧ ∀ b, z ≤ (c b * (G + 1))⁻¹ := (low (fun b => inv_pos.mpr (mul_pos (c0 b) G1)) one_pos).imp fun z hz => ⟨hz.1, hz.2.2⟩
  obtain ⟨d, d0, dδ, dall⟩ := low (β := Fin 2) (e := ![δ ^ 2 / 8, z * δ]) (fun i => by fin_cases i <;> simp <;> positivity) δ0
  have d1 : d ≤ δ ^ 2 / 8 := dall 0
  have d2 : d ≤ z * δ := dall 1
  obtain ⟨T, -, T0, N₀, all⟩ := all d d0 0
  refine ⟨T, d, N₀, fun b => ?_, fun E P R g U N Φ B hG hU one rest big => ?_⟩
  · have cG := mul_pos (c0 b) G1
    have h1 : c b * (G + 1) * z ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (zle b) cG.le
      rwa [mul_inv_cancel₀ cG.ne'] at this
    have h2 := mul_le_mul_of_nonneg_left d2 cG.le
    have h3 := mul_le_mul_of_nonneg_right h1 δ0.le
    show c b / 6 * ((G + 1) * d) ≤ δ
    linarith
  obtain ⟨J, _, χ, w, ρ, q, C, more⟩ := all E P R g U N Φ B hG hU one rest big
  refine ⟨J, inferInstance, χ, w, ρ, q, C, fun b br p p1 => ?_⟩
  obtain ⟨X, x1, t, t0, tT, more⟩ := more b br Finset.univ
  have k := more.trans_le (change_small B.inside C p1 x1 t0 tT d0.le)
  set η := ‖other (fun X => beside (κ := κ) (E b X)) p Φ‖ with hη
  have n0 : 0 ≤ η := norm_nonneg _
  have r : √(η ^ 2 + 2 * d) ≤ η + δ / 2 := by
    rw [show η + δ / 2 = √((η + δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  show c b / 6 * _ - δ ≤ η
  linarith

/-- **In the unchanging state itself, a body on which light acts has no state of its own.** No histories are needed to say this. Take a body in which light with the frequency of the wave `i` leaves no state alone, unless it has no force on this body (`Wakes`). For every state `p` of the body, the part of `Φ` in which the body is not in `p` has at least the length `c b` times the intensity of this light at the body (`intensity`), up to `δ`. So the body is entangled with the light or with other bodies. The theorem does not say with which of them. The light can have any number of waves with this frequency. -/
theorem no_body_state [Fintype β] [DecidableEq β] [DecidableEq κ] (pos : ∀ k ∈ s, 0 < f k) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Bodies E P h a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∀ b, Wakes (h b) (a b) s f (f i) → ∀ p : Q b, ‖p‖ = 1 → c b * intensity (E b) (a b) N s f (f i) Φ - δ ≤ ‖other (fun X => beside (κ := κ) (E b X)) p Φ‖ := by
  obtain ⟨c, c0, all⟩ := spread_out (W := W) pos h a hi G0 aG
  have G1 : 0 < G + 1 := by linarith
  refine ⟨fun b => c b / (G + 1), fun b => div_pos (c0 b) G1, fun δ δ0 => ?_⟩
  obtain ⟨T, d, N₀, small, all⟩ := all (δ / 2) (by positivity)
  refine ⟨N₀, fun E P R g U N Φ B hG hU one rest big b br p p1 => ?_⟩
  obtain ⟨J, _, χ, w, ρ, q, C, more⟩ := all E P R g U N Φ B hG hU one rest big
  have k := more b br p p1
  -- the force on the state of the body is at most the force
  have each : ∑ j, ‖χ j‖ ^ 2 * ‖force (a b) s f (f i) (fun k => ρ j k * w j k) (q j b)‖ ^ 2 ≤ (G + 1) * ∑ j, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    set F := force (a b) s f (f i) fun k => (ρ j k : ℂ) * w j k with hF
    have F0 : 0 ≤ ‖F‖ := norm_nonneg F
    have FG : ‖F‖ ≤ G + 1 := ((force_small (a b) (f i) (C.waves.force_le j)).trans (aG b)).trans (by linarith)
    have Fq : ‖F (q j b)‖ ≤ ‖F‖ := by simpa only [(C.has b).unit j, mul_one] using F.le_opNorm (q j b)
    have sq : ‖F (q j b)‖ ^ 2 ≤ (G + 1) * ‖F‖ := (pow_le_pow_left₀ (norm_nonneg _) Fq 2).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right FG F0)
    refine (mul_le_mul_of_nonneg_left sq (sq_nonneg ‖χ j‖)).trans (le_of_eq ?_)
    rw [might]; ring
  have li := (abs_le.mp (C.light b (f i))).1
  have cG : 0 < c b / (G + 1) := div_pos (c0 b) G1
  have h1 := mul_le_mul_of_nonneg_left each cG.le
  have h2 := mul_le_mul_of_nonneg_left li cG.le
  have e1 : c b / (G + 1) * ((G + 1) * ∑ j, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2) = c b * ∑ j, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 := by field_simp
  have d0 : 0 ≤ d := (abs_nonneg _).trans (C.light b (f i))
  have h3 : c b / (G + 1) * d ≤ δ / 2 := by
    refine le_trans ?_ (small b)
    rw [div_mul_eq_mul_div, div_le_iff₀ G1]
    have : d ≤ (G + 1) * d * (G + 1) := by nlinarith [mul_nonneg G0 d0, mul_nonneg (mul_nonneg G0 G0) d0]
    linarith [mul_le_mul_of_nonneg_left this (c0 b).le]
  rw [e1] at h1
  rw [mul_neg, mul_sub] at h2
  show c b / (G + 1) * _ - δ ≤ _
  linarith

/-- **The same with the strength of the wave**, if the body acts on one wave of this frequency only. The part of `Φ` in which the body is not in `p` has at least the length `c b` times the size of the interaction times the mean strength of the wave `i`, up to `δ`. -/
theorem one_wave_state [Fintype β] [DecidableEq β] [DecidableEq κ] (pos : ∀ k ∈ s, 0 < f k) (h : ∀ b, Q b →L[ℂ] Q b) (a : ∀ b, κ → Q b →L[ℂ] Q b) {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Bodies E P h a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∀ b, Wakes (h b) (a b) s f (f i) → ∀ p : Q b, ‖p‖ = 1 → c b * (‖a b i‖ * (⟪Φ, dim i (N i) Φ⟫_ℂ).re) - δ ≤ ‖other (fun X => beside (κ := κ) (E b X)) p Φ‖ := by
  obtain ⟨c, c0, all⟩ := spread_out (W := W) pos h a hi G0 aG
  refine ⟨c, c0, fun δ δ0 => ?_⟩
  obtain ⟨T, d, N₀, small, all⟩ := all (δ / 2) (by positivity)
  refine ⟨N₀, fun E P R g U N Φ B hG hU one rest big b br p p1 => ?_⟩
  obtain ⟨J, _, χ, w, ρ, q, C, more⟩ := all E P R g U N Φ B hG hU one rest big
  have k := more b br p p1
  have e : ∑ j, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 = ‖a b i‖ * ∑ j, ρ j i * ‖χ j‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [might_one (a b) hi single (C.waves.strengths j i).1 (C.waves.phases j i)]; ring
  have d0 : 0 ≤ d := (abs_nonneg _).trans (C.strong i hi)
  have aS : ‖a b i‖ ≤ G + 1 := ((Finset.single_le_sum (f := fun k => ‖a b k‖) (fun _ _ => norm_nonneg _) hi).trans (aG b)).trans (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.mp (C.strong i hi)).1 (norm_nonneg (a b i))) (c0 b).le
  have h2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right aS d0) (c0 b).le).trans (small b)
  rw [mul_neg, mul_sub, mul_neg, mul_sub] at h1
  rw [e] at k
  linarith

#print axioms goes_on
#print axioms body_rate
#print axioms low
#print axioms one_time
#print axioms change_small
#print axioms spread_out
#print axioms no_body_state
#print axioms one_wave_state
end Commontime
