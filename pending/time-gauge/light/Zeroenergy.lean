import Forcestates
import Strongstate

/- **Strong light and matter in a closed universe whose whole energy is zero.** In `Truestates` and `Forcestates` the solutions of the equation without time have some energy `E`. In a closed universe the energy of the whole is zero. Here the size of the universe is added, as in `Populated`: its level `m` has the energy `-2 m`. The matter gets a constant energy `e` of size at most one, which fills the rest. Then the same states of light and matter solve the equation without time with the energy zero (`none_left`), and the light and the force are as strong as before (`bright_universe`, `strong_universe`). In these states the size has one sharp level. It does not swing. -/
namespace Zeroenergy
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
open OneTime (turn turn_add)
open Waveclocks (Field energy)
open Portrait (area)
open Geomcount Cutstates Pairsums Lightforce Forcestates
open Asklight (acts seen)
open Lightclock (Timeless)
open Populated (sizes does)
open Anymatter (floor floors floor_does floor_back)
open Strongstate (later later_at)

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {A : κ → W →L[ℂ] W} {E : ℝ} {Φ : (κ →₀ ℕ) → W}

theorem floor_norm (m : ℕ) (w : W) : ‖floor m w‖ = ‖w‖ := by
  have a := (floors (fun _ => LinearIsometryEquiv.refl ℂ W) 0).apart m m w w
  rw [if_pos rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at a
  have b : ‖floor m w‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b

/-- Size and matter without light, seen backwards. -/
theorem size_back (e : ℝ) (m : ℕ) (t : ℝ) (w : W) : (sizes (later e R) t).symm (floor m w) = turn ((e - 2 * m) * t) • floor m ((R t).symm w) := by
  apply (sizes (later e R) t).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, (floors (later e R) 0).turns, later_at, LinearIsometryEquiv.apply_symm_apply, map_smul, smul_smul, smul_smul, ← turn_add, ← turn_add]
  have : -e * t + (2 * m * t + (e - 2 * m) * t) = 0 := by ring
  rw [this, show turn 0 = 1 by simp [turn], one_smul]

/-- The interaction is the same at every size. -/
theorem acts_floor (m : ℕ) (n : κ →₀ ℕ) : acts (does A) (fun n => floor m (Φ n)) n = floor m (acts A Φ n) := by
  simp only [acts, map_sum, map_add, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [floor_back, does, floor_does]

/-- **The energy of the whole is zero.** `Φ` solves the equation without time with the energy `E`. The universe has the size with the level `m`, and the matter has a further constant energy `e = 2 m - E`. Then light, matter and size together solve the equation without time with the energy zero. -/
theorem none_left (true_ : Timeless f R A E Φ) {m : ℕ} {e : ℝ} (fits : e = 2 * m - E) : Timeless f (sizes (later e R)) (does A) 0 fun n => floor m (Φ n) := fun n s => by
  have a := ((floor (Q := W) m).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (true_ n s)
  have b : ∀ (s : ℝ) (w : W), turn ((energy f n - 0) * s) • (sizes (later e R) s).symm (floor m w) = floor m (turn ((energy f n - E) * s) • (R s).symm w) := fun s w => by
    rw [size_back, map_smul, smul_smul, ← turn_add, fits]
    congr 2
    ring
  simp only [acts_floor, b]
  refine a.congr_deriv ?_
  exact map_smul (floor (Q := W) m) _ _

/-- There is a level of the size that fits. -/
theorem size_fits (E0 : 0 ≤ E) : ∃ (m : ℕ) (e : ℝ), e = 2 * m - E ∧ |e| ≤ 1 := by
  have a := Nat.floor_le (by positivity : 0 ≤ (E + 1) / 2)
  have b := Nat.lt_floor_add_one ((E + 1) / 2)
  exact ⟨⌊(E + 1) / 2⌋₊, _, rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem seen_floor (adds : Summable fun n => ‖Φ n‖ ^ 2) (m : ℕ) (z : κ → ℂ) : seen (fun n => floor m (Φ n)) z = floor m (seen Φ z) := by
  have a := (Asklight.seen_sum adds z).mapL (floor (Q := W) m)
  simp only [map_smul] at a
  exact a.tsum_eq

theorem shines_floor [DecidableEq κ] {ε X : ℝ} (s : Shines f ε X Φ) (m : ℕ) : Shines f ε X fun n => floor m (Φ n) := by
  refine ⟨?_, ?_, ?_, fun p => ?_⟩
  · simpa only [floor_norm] using s.one
  · simpa only [floor_norm] using s.many
  · simpa only [floor_norm] using s.mean
  · simpa only [Upto, floor_norm] using s.tame p

theorem felt_floor {r : κ → ℝ} {y p X : ℝ} (o : Felt r y p X Φ) (adds : Summable fun n => ‖Φ n‖ ^ 2) (m : ℕ) : Felt r y p X fun n => floor m (Φ n) := by
  refine ⟨?_, ?_⟩
  · simpa only [seen_floor adds, floor_norm] using o.mean
  · simpa only [seen_floor adds, floor_norm] using o.often

/-- **For every matter with finitely many levels there is a closed universe with strong light and with no energy as a whole.** There are finitely many waves with frequencies `f k > 0`, and some of the frequencies may be equal. The matter has any law `R` of its own that is continuous in time and does the same at every time, and it acts on the wave `k` by any fixed operator `A k`. For every energy `X` that is large enough there are a level `m` of the size, a constant energy `e` of the matter with `|e| ≤ 1` and a state of light, matter and size that solves the equation without time with the energy zero. With a chance of at least `1 - ε` all waves have many quanta at once, as `Shines` says. The level `m` grows at least in step with `X`. -/
theorem bright_universe [DecidableEq κ] [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (A : κ → W →L[ℂ] W) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ X, X₀ ≤ X → ∃ (m : ℕ) (e : ℝ) (Φ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ (1 - ε) * ε / (32 * Fintype.card κ) * X ≤ 2 * m + 1 ∧ 2 * m ≤ top (Fintype.card κ) ε X + 1 ∧ (∀ n, ∃ w, Φ n = floor m w) ∧ Timeless f (sizes (later e R)) (does A) 0 Φ ∧ Shines f ε X Φ := by
  obtain ⟨h, -, hh⟩ := Boxlaw.matter cont group
  obtain ⟨X₀, X₀0, states⟩ := bright_states pos cont group hh A e0 e1
  refine ⟨X₀, X₀0, fun X hX => ?_⟩
  have X0 := X₀0.trans_le hX
  obtain ⟨E, Φ, lowE, hE, -, true_, s⟩ := states X hX
  have g0 : 0 < 1 - ε := by linarith
  obtain ⟨m, e, fits, small⟩ := size_fits (le_trans (by positivity) lowE)
  have k := abs_le.mp small
  exact ⟨m, e, _, small, by linarith, by linarith, fun n => ⟨Φ n, rfl⟩, none_left true_ fits, shines_floor s m⟩

/-- **A closed universe with no energy as a whole, in which the field is strong for every body.** Everything is as in `bright_universe`, but the frequencies are pairwise different. There are finitely many bodies `b`. The body `b` feels the field with the couplings `r b k`, and at least one of them is not zero. The numbers `X₀`, `y b > 0` and `p b > 0` do not depend on `X`. The mean square of the field that the body `b` feels is at least `y b * X`, and with a chance of at least `p b` its square is at least half of this number. -/
theorem strong_universe [DecidableEq κ] [FiniteDimensional ℂ W] [Nontrivial W] [Nonempty κ] (pos : ∀ k, 0 < f k) (diff : ∀ k l, k ≠ l → f k ≠ f l) (cont : ∀ w, Continuous fun t => R t w) (group : ∀ s t w, R (s + t) w = R s (R t w)) (A : κ → W →L[ℂ] W) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) {β : Type*} [Fintype β] (r : β → κ → ℝ) (some : ∀ b, ∃ k, r b k ≠ 0) :
    ∃ (X₀ : ℝ) (y p : β → ℝ), 0 < X₀ ∧ (∀ b, 0 < y b ∧ 0 < p b) ∧ ∀ X, X₀ ≤ X → ∃ (m : ℕ) (e : ℝ) (Φ : (κ →₀ ℕ) → Field Unit W), |e| ≤ 1 ∧ (1 - ε) * ε / (32 * Fintype.card κ) * X ≤ 2 * m + 1 ∧ 2 * m ≤ top (Fintype.card κ) ε X + 1 ∧ (∀ n, ∃ w, Φ n = floor m w) ∧ Timeless f (sizes (later e R)) (does A) 0 Φ ∧ Shines f ε X Φ ∧ ∀ b, Felt (r b) (y b) (p b) X Φ := by
  obtain ⟨X₀, y, p, X₀0, good, states⟩ := strong_field pos diff cont group A e0 e1 r some
  refine ⟨X₀, y, p, X₀0, good, fun X hX => ?_⟩
  have X0 := X₀0.trans_le hX
  obtain ⟨E, Φ, lowE, hE, true_, s, o⟩ := states X hX
  have g0 : 0 < 1 - ε := by linarith
  obtain ⟨m, e, fits, small⟩ := size_fits (le_trans (by positivity) lowE)
  have k := abs_le.mp small
  exact ⟨m, e, _, small, by linarith, by linarith, fun n => ⟨Φ n, rfl⟩, none_left true_ fits, shines_floor s m, fun b => felt_floor (o b) s.one.summable m⟩

#print axioms floor_norm
#print axioms size_back
#print axioms acts_floor
#print axioms none_left
#print axioms size_fits
#print axioms seen_floor
#print axioms shines_floor
#print axioms felt_floor
#print axioms bright_universe
#print axioms strong_universe
end Zeroenergy
