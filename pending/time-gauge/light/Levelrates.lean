import Leastlevels

/- **A body that is nearly in one state, in the histories.** The histories of the whole are those of `Populated.Moving`. They exist for every unchanging state, whatever the body is. Here the body is never asked for its state in a history. Instead: if the body is nearly in the state `p` in the whole, then it is nearly in `p` in the histories at all times (`stays_near`), so hardly anything about it changes (`near_calm`). And if hardly anything changes, then the light of one frequency does hardly anything to a quantity with a rate, in the mean of each history (`mean_light`), and the body alone does hardly anything to it either (`mean_alone`). No theorem here needs finitely many levels. -/
namespace Levelrates
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves drive)
open Waveclocks (Field law beside hand)
open Truecounts (dim)
open Friedmann (step step_at)
open Standstill Restless Onlyeven Samepitch Ownstate Pushed Nothingacts Everystate Anylight Bodylaw Eachbody Notalone Populated

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {g : κ → W →L[ℂ] W} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {T ε γ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ}

/-- The histories of an unchanging state have one classical wave each. -/
theorem waves (h : Moving f R U g N s Φ T ε χ w ρ) : Waves f R U g N s T ε χ w ρ := ⟨h.phases, h.strengths, h.chances, h.goes, h.keeps, h.obeys⟩

/-- **If the body is nearly in the state `p` in the whole, it is nearly in `p` in the histories at all times.** -/
theorem stays_near (hE : Inside E) (h : Moving f R U g N s Φ T ε χ w ρ) {p : Q} (one : ‖p‖ = 1) (e0 : 0 ≤ ε) {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    ∑ j, ‖other (fun X => beside (κ := κ) (E X)) p (U t (χ j))‖ * ‖χ j‖ ≤ √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε) := by
  have hF := hE.next (κ := κ)
  have two : ‖E ((1 : Q →L[ℂ] Q) - step p p)‖ ≤ 2 := by
    refine (hE.small _).trans ((norm_sub_le _ _).trans ?_)
    have : ‖step p p‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by
      rw [step_at, norm_smul, one, mul_one]
      exact (norm_inner_le_norm (𝕜 := ℂ) p v).trans (by rw [one])
    linarith [show ‖(1 : Q →L[ℂ] Q)‖ ≤ 1 from norm_id_le]
  have all : ∑ j, ‖other (fun X => beside (κ := κ) (E X)) p (U t (χ j))‖ ^ 2 ≤ ‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε := by
    have k := (Complex.abs_re_le_norm _).trans (h.shows t t0 tT (E (1 - step p p)))
    rw [Complex.sub_re, Complex.re_sum] at k
    have e : ∑ j, ‖other (fun X => beside (κ := κ) (E X)) p (U t (χ j))‖ ^ 2 = ∑ j, (⟪U t (χ j), beside (E (1 - step p p)) (U t (χ j))⟫_ℂ).re := Finset.sum_congr rfl fun j _ => other_shows hF one _
    rw [e, other_shows hF one]
    have := (abs_le.mp k).2
    have := mul_le_mul_of_nonneg_left two e0
    linarith
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  rw [h.chances, Real.sqrt_one, mul_one]
  exact Real.sqrt_le_sqrt all

/-- **Then hardly anything about the body changes in the histories.** -/
theorem near_calm (hE : Inside E) (h : Moving f R U g N s Φ T ε χ w ρ) {p : Q} (one : ‖p‖ = 1) (e0 : 0 ≤ ε) : Calm U E χ T (6 * √(‖other (fun X => beside (κ := κ) (E X)) p Φ‖ ^ 2 + 2 * ε)) := fun B small t t0 tT => by
  have hF := hE.next (κ := κ)
  have each : ∀ j t, ‖mean U (χ j) (beside (E B)) t - ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪p, B p⟫_ℂ‖ ≤ 3 * (‖other (fun X => beside (κ := κ) (E X)) p (U t (χ j))‖ * ‖χ j‖) := fun j t => by
    have := near_state hF one small (U t (χ j))
    rwa [LinearIsometryEquiv.norm_map] at this
  have p1 := stays_near hE h one e0 t0 tT
  have p2 := stays_near hE h one e0 le_rfl (t0.trans tT)
  have sum : stir (fun _ => U) χ (beside (E B)) t ≤ ∑ j, (3 * (‖other (fun X => beside (κ := κ) (E X)) p (U t (χ j))‖ * ‖χ j‖) + 3 * (‖other (fun X => beside (κ := κ) (E X)) p (U 0 (χ j))‖ * ‖χ j‖)) := Finset.sum_le_sum fun j _ => by
    refine le_trans ?_ (add_le_add (each j t) (each j 0))
    rw [← norm_neg (mean U (χ j) (beside (E B)) 0 - _)]
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    congr 1; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at sum
  linarith

section one
variable (hE : Inside E) (feels : Feels E a g s) (h : Waves f R U g N s T ε χ w ρ) (cont : ∀ v, Continuous fun t => R t v) (T0 : 0 < T) (e0 : 0 ≤ ε) {B C : Q →L[ℂ] Q} (r : Rate R (E B) (E C)) (sp : Spaced f s γ)
include hE feels h cont T0 e0 r sp

/-- If hardly anything happens to the body, the light of the frequency `f i` does hardly anything to `B` in the mean of each history. The body need not have a state of its own in the histories. -/
theorem mean_light {i : κ} (hi : i ∈ s) {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ (E B) (E C) (f i) t ≤ Y) :
    ∑ j, ‖mean U (χ j) (beside (E (acts (force a s f (f i) fun k => ρ j k * w j k) B))) 0‖ ≤ Y + slack g s (E B) (E C) T ε γ (f i) := by
  obtain ⟨μ, hμ, near, begin_⟩ := wave_laws h cont T0 e0
  have fi := (sp.pos.trans_le (sp.high i hi)).le
  have k := pitch_light hμ (fun j k => h.force_le j k) h.chances (rate_beside r) sp hi T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) fi).trans (add_le_add (calm t t0 tT) le_rfl)
  refine ((Finset.sum_congr rfl fun j _ => ?_).trans_le k).trans ?_
  · rw [begin_, force_beside, acts_beside, force_feels hE feels]
  · rw [add_assoc]
    exact add_le_add le_rfl (slack_ge fi T0 e0 sp.pos)

end one

omit [CompleteSpace Q] in
/-- If hardly anything happens to a quantity `B` with the rate `C`, then `C` has a small mean in each history: without the light, `B` would hardly change either. -/
theorem mean_alone (h : Waves f R U g N s T ε χ w ρ) (cont : ∀ v, Continuous fun t => R t v) (T0 : 0 < T) (e0 : 0 ≤ ε) {B C : W →L[ℂ] W} (r : Rate R B C) (sp : Spaced f s γ) {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ B C 0 t ≤ Y) :
    ∑ j, ‖mean U (χ j) (beside C) 0‖ ≤ Y + slack g s B C T ε γ 0 := by
  obtain ⟨μ, hμ, near, begin_⟩ := wave_laws h cont T0 e0
  have k := pitch_alone hμ (fun j k => h.force_le j k) h.chances (rate_beside r) sp T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) le_rfl).trans (add_le_add (calm t t0 tT) le_rfl)
  refine ((Finset.sum_congr rfl fun j _ => ?_).trans_le k).trans ?_
  · rw [begin_]
  · rw [add_assoc]
    exact add_le_add le_rfl (slack_ge le_rfl T0 e0 sp.pos)

#print axioms waves
#print axioms stays_near
#print axioms near_calm
#print axioms mean_light
#print axioms mean_alone
end Levelrates
