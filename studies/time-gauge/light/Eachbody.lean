import Bodylaw
import Anylight

/- **One body among others in strong light always changes.** `Everystate` is about matter that is all there is beside the light. Here the body is one of several things that act on the same light. The others can be anything, as long as they do not act on the body directly. Take any division of a state into histories with one classical wave in each of them (`Waves`), in which this body has a state of its own (`Has`). If no light of this frequency that has a force on the body leaves a state of the body alone (`Anylight.Wakes`), then the body changes at least as much as this force is strong (`body_moves`). There can be any number of waves of one frequency. This holds in every selection of the histories by itself (`body_moves_in`). So two bodies change in the same histories, and not one of them here and the other one there. -/
namespace Eachbody
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn)
open Inlight (Evolves drive)
open Waveclocks (Field law beside hand)
open Truecounts (dim)
open Atomlight (beside_star beside_drive carry)
open Friedmann (step)
open Standstill Restless Onlyeven Samepitch Ownstate Pushed Nothingacts Everystate Anylight Bodylaw

variable {κ : Type*} [Countable κ] {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Histories with one classical wave each.** In the history `j` the wave `k` has the phase `w j k` and the amplitude `ρ j k`. The phase goes on at the frequency of the wave, and everything except the light obeys Schrödinger's equation with the force of this wave. These are the parts of `Populated.Moving` that do not speak about the divided state. -/
structure Waves (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (s : Finset κ) (T ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) : Prop where
  phases : ∀ j k, ‖w j k‖ = 1
  strengths : ∀ j k, 0 ≤ ρ j k ∧ ρ j k ≤ 1
  chances : ∑ j, ‖χ j‖ ^ 2 = 1
  goes : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  keeps : ∀ t, 0 ≤ t → t ≤ T → ∀ k ∈ s, ∑ j, ‖dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)‖ ^ 2 ≤ ε ^ 2
  obeys : ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ (t * ε) ^ 2

/-- **The body has a state of its own in each history** at the time zero: the state `q j` in the history `j`. -/
structure Has (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) {J : Type} (χ : J → Field κ W) (q : J → Q) : Prop where
  unit : ∀ j, ‖q j‖ = 1
  own : ∀ j, beside (E (step (q j) (q j))) (χ j) = χ j

variable {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {E : (Q →L[ℂ] Q) → (W →L[ℂ] W)} {g : κ → W →L[ℂ] W} {a : κ → Q →L[ℂ] Q} {N : κ → ℕ} {s : Finset κ} {T ε γ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → Q}

theorem Waves.weaker {T' ε' : ℝ} (h : Waves f R U g N s T' ε' χ w ρ) (hT : T ≤ T') (e0 : 0 ≤ ε') (hε : ε' ≤ ε) : Waves f R U g N s T ε χ w ρ where
  phases := h.phases
  strengths := h.strengths
  chances := h.chances
  goes t t0 tT k hk := (h.goes t t0 (tT.trans hT) k hk).trans (pow_le_pow_left₀ e0 hε 2)
  keeps t t0 tT k hk := (h.keeps t t0 (tT.trans hT) k hk).trans (pow_le_pow_left₀ e0 hε 2)
  obeys t t0 tT m hm := (h.obeys t t0 (tT.trans hT) m hm).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_left hε t0) 2)

theorem Waves.force_le (h : Waves f R U g N s T ε χ w ρ) (j : J) (k : κ) : ‖(ρ j k : ℂ) * w j k‖ ≤ 1 := by
  rw [norm_mul, h.phases, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.strengths j k).1]
  exact (h.strengths j k).2

/-- The histories with the laws of everything except the light in them. -/
theorem wave_laws (h : Waves f R U g N s T ε χ w ρ) (cont : ∀ v, Continuous fun t => R t v) (T0 : 0 < T) (e0 : 0 ≤ ε) : ∃ μ : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves (law (κ := κ) f R) (law f (μ j)) (drive (fun k => beside (g k)) (fun k => -f k) s fun k => ρ j k * w j k)) ∧
    (∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖U t (χ j) - law f (μ j) t (χ j)‖ ^ 2 ≤ (T * ε) ^ 2) ∧ ∀ X : Field κ W →L[ℂ] Field κ W, ∀ j, mean (law f (μ j)) (χ j) X 0 = mean U (χ j) X 0 := by
  obtain ⟨μ, hμ⟩ := Lawstands.wave_laws cont g s fun j k => (ρ j k : ℂ) * w j k
  refine ⟨μ, fun j => ?_, fun t t0 tT => (h.obeys t t0 tT μ hμ).trans (pow_le_pow_left₀ (mul_nonneg t0 e0) (mul_le_mul_of_nonneg_right tT e0) 2), fun X j => ?_⟩
  · have := carry (κ := κ) (f := f) (hμ j) (fun t => Truelight.drive_le g _ s (h.force_le j) t) fun t => by rw [beside_star, (hμ j).sym]
    simpa only [beside_drive] using this
  · have z := h.obeys 0 le_rfl T0.le μ hμ
    rw [square_zero] at z
    have n := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ((Finset.single_le_sum (f := fun j => ‖U 0 (χ j) - law f (μ j) 0 (χ j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans z) (sq_nonneg _))
    rw [mean, mean, sub_eq_zero.mp (norm_eq_zero.mp n)]

omit [Fintype J] in
/-- At the time zero the body shows the means of its own state. -/
theorem has_mean (hE : Inside E) (h : Has E χ q) (start : ∀ x, U 0 x = x) (X : Q →L[ℂ] Q) (j : J) : mean U (χ j) (beside (E X)) 0 = ((‖χ j‖ ^ 2 : ℝ) : ℂ) * ⟪q j, X (q j)⟫_ℂ := by
  rw [mean, start, own_shows hE (h.own j)]

omit [Countable κ] in
/-- The common force of everything acts on the body as the force on the body does. -/
theorem force_feels (hE : Inside E) (feels : Feels E a g s) (v : ℝ) (z : κ → ℂ) (B : Q →L[ℂ] Q) : acts (force g s f v z) (E B) = E (acts (force a s f v z) B) := by
  have sum : ∀ (S : Finset κ) (F : κ → Q →L[ℂ] Q), E (∑ k ∈ S, F k) = ∑ k ∈ S, E (F k) := fun S F =>
    map_sum (⟨⟨E, hE.add⟩, fun c A => hE.smul c A⟩ : (Q →L[ℂ] Q) →ₗ[ℂ] (W →L[ℂ] W)) F S
  rw [acts_force, acts_force, sum]
  exact Finset.sum_congr rfl fun k hk => by rw [hE.smul, feels k (Finset.mem_filter.mp hk).1]

/-- A calm body has calm rates. -/
theorem calm_rates (hE : Inside E) (feels : Feels E a g s) {y : ℝ} (h : Calm U E χ T y) (B C : Q →L[ℂ] Q) {c t : ℝ} (c0 : 0 ≤ c) (t0 : 0 ≤ t) (tT : t ≤ T) : stirred U g s χ (E B) (E C) c t ≤ y * (c * ‖B‖ + load a s B C) := by
  have e : stirred U g s χ (E B) (E C) c t = stirred U (fun k => E (a k)) s χ (E B) (E C) c t := by
    rw [stirred, stirred, bustle, bustle]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun k hk => ?_))
    rw [beside_star, beside_star, acts_beside, acts_beside, acts_beside, acts_beside, feels k hk, feels.back hE hk, hE.acts, ← hE.star, hE.acts]
  rw [e]
  exact calm_stirred hE h a s B C c0 t0 tT

section one
variable (hE : Inside E) (feels : Feels E a g s) (h : Waves f R U g N s T ε χ w ρ) (has : Has E χ q) (cont : ∀ v, Continuous fun t => R t v) (start : ∀ x, U 0 x = x) (T0 : 0 < T) (e0 : 0 ≤ ε) {B C : Q →L[ℂ] Q} (r : Rate R (E B) (E C)) (sp : Spaced f s γ)
include hE feels h has cont start T0 e0 r sp

/-- If hardly anything happens to the body, the light of the frequency `f i` does hardly anything to `B` in the states of the body. -/
theorem body_light {i : κ} (hi : i ∈ s) {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ (E B) (E C) (f i) t ≤ Y) :
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (force a s f (f i) fun k => ρ j k * w j k) B (q j)⟫_ℂ‖ ≤ Y + slack g s (E B) (E C) T ε γ (f i) := by
  obtain ⟨μ, hμ, near, begin_⟩ := wave_laws h cont T0 e0
  have fi := (sp.pos.trans_le (sp.high i hi)).le
  have k := pitch_light hμ (fun j k => h.force_le j k) h.chances (rate_beside r) sp hi T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) fi).trans (add_le_add (calm t t0 tT) le_rfl)
  refine ((Finset.sum_congr rfl fun j _ => ?_).trans_le k).trans ?_
  · rw [begin_, force_beside, acts_beside, force_feels hE feels, has_mean hE has start, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  · rw [add_assoc]
    exact add_le_add le_rfl (slack_ge fi T0 e0 sp.pos)

omit feels in
/-- If hardly anything happens to the body, it would hardly change without the light either. -/
theorem body_alone {Y : ℝ} (calm : ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ (E B) (E C) 0 t ≤ Y) :
    ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, C (q j)⟫_ℂ‖ ≤ Y + slack g s (E B) (E C) T ε γ 0 := by
  obtain ⟨μ, hμ, near, begin_⟩ := wave_laws h cont T0 e0
  have k := pitch_alone hμ (fun j k => h.force_le j k) h.chances (rate_beside r) sp T0 fun t t0 tT => (bustle_near h.chances (mul_nonneg T0.le e0) (near t t0 tT) (near 0 le_rfl T0.le) le_rfl).trans (add_le_add (calm t t0 tT) le_rfl)
  refine ((Finset.sum_congr rfl fun j _ => ?_).trans_le k).trans ?_
  · rw [begin_, has_mean hE has start, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  · rw [add_assoc]
    exact add_le_add le_rfl (slack_ge le_rfl T0 e0 sp.pos)

end one

section main
variable [FiniteDimensional ℂ Q]

/-- **One body among others changes as much as the light is strong.** The body has finitely many levels, the energy `h` and the interactions `a k`. No light with the frequency of the wave `i` that has a force on the body leaves a state of the body alone (`Wakes`). All bodies together act on the light with a strength of at most `G`. Then there is a number `c > 0` with the following property. For every error `δ` there are a time `T` and an error `ε`. Take any histories with one classical wave each (`Waves`, up to `T` and `ε`) in which the body has a state of its own. If every quantity of the body with a size of at most one changes in them by at most `y`, added up over them, then `y` is at least `c` times the mean strength with which the light of this frequency acts on the body (`might`), up to `δ`. -/
theorem body_moves (sp : Spaced f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (wakes : Wakes h a s f (f i)) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q),
    Inside E → Feels E a g s → ∑ k ∈ s, ‖g k‖ ≤ G → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → Waves f R U g N s T ε χ w ρ → Has E χ q → ∀ y, Calm U E χ T y →
      c * ∑ j, might a s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 ≤ y + δ := by
  obtain ⟨c, c0, floor⟩ := least_force wakes
  have fpos : ∀ k ∈ s, 0 ≤ f k := fun k hk => (sp.pos.trans_le (sp.high k hk)).le
  have F0 : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg fpos
  have fi : 0 < f i := sp.pos.trans_le (sp.high i hi)
  set L := f i + 2 * ‖h‖ + 4 * G with hL
  have L0 : 0 < L := by positivity
  set D := 3 * (Module.finrank ℂ Q : ℝ) ^ 2 * L + 1 with hD
  have D0 : 0 < D := by positivity
  refine ⟨c / D, div_pos c0 D0, fun δ δ0 => ?_⟩
  obtain ⟨T, ε, T0, ε0, -, small⟩ := no_slack (κ := κ) (W := W) G0 zero_le_one (by positivity : 0 ≤ 2 * ‖h‖) F0 sp.pos (mul_pos L0 δ0)
  refine ⟨T, ε, T0, ε0, fun E R U g N J _ χ w ρ q hE feels hG cont start rate wav has y calm => ?_⟩
  have y0 := calm_pos calm T0.le
  have sizeC : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ‖Complex.I • acts h B‖ ≤ 2 * ‖h‖ := fun B b1 => by
    rw [norm_smul, Complex.norm_I, one_mul]
    refine (acts_norm h B).trans ?_
    linarith [mul_le_mul_of_nonneg_left b1 (norm_nonneg h)]
  have few : ∀ (B : Q →L[ℂ] Q), ‖B‖ ≤ 1 → ∀ v, 0 ≤ v → v ≤ f i → ∀ t, 0 ≤ t → t ≤ T → stirred U g s χ (E B) (E (Complex.I • acts h B)) v t ≤ y * L := fun B b1 v v0 vf t t0 tT => by
    refine (calm_rates hE feels calm B (Complex.I • acts h B) v0 t0 tT).trans (mul_le_mul_of_nonneg_left ?_ y0)
    have := load_le G0 aG b1 (sizeC B b1)
    have := mul_le_of_le_one_right v0 b1
    linarith
  have light : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts (force a s f (f i) fun k => ρ j k * w j k) B (q j)⟫_ℂ‖ ≤ y * L + L * δ := fun B b1 => by
    have l := body_light hE feels wav has cont start T0 ε0.le (rate B) sp hi fun t t0 tT => few B b1 (f i) fi.le le_rfl t t0 tT
    have sl := small g s _ _ (f i) hG ((hE.small B).trans b1) ((hE.small _).trans (sizeC B b1)) fi.le (Finset.single_le_sum fpos hi)
    exact l.trans (by linarith)
  have alone : ∀ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 → ∑ j, ‖χ j‖ ^ 2 * ‖⟪q j, acts h B (q j)⟫_ℂ‖ ≤ y * L + L * δ := fun B b1 => by
    have l := body_alone hE wav has cont start T0 ε0.le (rate B) sp fun t t0 tT => few B b1 0 le_rfl fi.le t t0 tT
    have sl := small g s _ _ 0 hG ((hE.small B).trans b1) ((hE.small _).trans (sizeC B b1)) le_rfl F0
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_le (l.trans (by linarith))
    rw [ContinuousLinearMap.smul_apply, inner_smul_right, norm_mul, Complex.norm_I, one_mul]
  have p1 := all_steps (p := fun j => ‖χ j‖ ^ 2) (fun _ => sq_nonneg _) has.unit (fun _ => h) alone
  have p2 := all_steps (p := fun j => ‖χ j‖ ^ 2) (fun _ => sq_nonneg _) has.unit _ light
  have p3 := all_steps (p := fun j => ‖χ j‖ ^ 2) (fun _ => sq_nonneg _) has.unit _ (both_ways _ light)
  have each : c * ∑ j, might a s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 ≤ ∑ j, ‖χ j‖ ^ 2 * hit h (force a s f (f i) fun k => ρ j k * w j k) (q j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := floor (q j) (has.unit j) (fun k => ρ j k * w j k) (wav.force_le j)
    exact (le_of_eq (by rw [might]; ring)).trans (mul_le_mul_of_nonneg_left this (sq_nonneg ‖χ j‖))
  have sum : ∑ j, ‖χ j‖ ^ 2 * hit h (force a s f (f i) fun k => ρ j k * w j k) (q j) ≤ (y + δ) * (D - 1) := by
    simp only [hit, mul_add, Finset.sum_add_distrib]
    refine (add_le_add p1 (add_le_add p2 p3)).trans (le_of_eq ?_)
    rw [hD]; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ D0]
  have : 0 ≤ y + δ := by positivity
  linarith [each.trans sum]

/-- How much the mean of `X` changes in the selected histories from the time zero to the time `t`. -/
noncomputable def change (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (χ : J → Field κ W) (S : Finset J) (X : Field κ W →L[ℂ] Field κ W) (t : ℝ) : ℝ := ∑ j ∈ S, ‖mean U (χ j) X t - mean U (χ j) X 0‖

/-- **The body changes in every selection of the histories.** This is `body_moves` for any set `S` of the histories: some quantity of the body with a size of at most one changes in them by more than `c` times the strength with which the light acts on the body in them, up to `δ`. -/
theorem body_moves_in (sp : Spaced f s γ) (h : Q →L[ℂ] Q) (a : κ → Q →L[ℂ] Q) {i : κ} (hi : i ∈ s) (wakes : Wakes h a s f (f i)) {G : ℝ} (G0 : 0 ≤ G) (aG : ∑ k ∈ s, ‖a k‖ ≤ G) : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ (E : (Q →L[ℂ] Q) → (W →L[ℂ] W)) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q),
    Inside E → Feels E a g s → ∑ k ∈ s, ‖g k‖ ≤ G → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → (∀ B, Rate R (E B) (E (Complex.I • acts h B))) → Waves f R U g N s T ε χ w ρ → Has E χ q →
      ∀ S : Finset J, ∃ B : Q →L[ℂ] Q, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c * ∑ j ∈ S, might a s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside (E B)) t := by
  obtain ⟨c, c0, all⟩ := body_moves (W := W) sp h a hi wakes G0 aG
  refine ⟨c, c0, fun δ δ0 => ?_⟩
  obtain ⟨T, ε, T0, ε0, all⟩ := all (δ / 2) (by positivity)
  set l := min 1 (δ / (2 * (c * (G + 1)))) with hl
  have l0 : 0 < l := lt_min one_pos (by positivity)
  refine ⟨T, ε * √l, T0, mul_pos ε0 (Real.sqrt_pos.mpr l0), fun E R U g N J _ χ w ρ q hE feels hG cont start rate wav has S => ?_⟩
  by_contra none
  push_neg at none
  set p := ∑ j ∈ S, ‖χ j‖ ^ 2 with hp
  have p0 : 0 ≤ p := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have p1 : p ≤ 1 := by rw [← wav.chances]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  set r₀ : J → ℝ := fun j => might a s f (f i) (ρ j) (w j) with hr₀
  have ρp : ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 ≤ (G + 1) * p := by
    rw [hp, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (((might_small a _ (wav.force_le j)).trans aG).trans (by linarith)) (sq_nonneg _)
  have still : 0 ≤ c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ := by
    refine le_trans ?_ (none 0 (by rw [norm_zero]; exact zero_le_one) 0 le_rfl T0.le)
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have lp : l ≤ p := by
    by_contra lt
    push_neg at lt
    have k1 := mul_le_mul_of_nonneg_left (ρp.trans (mul_le_mul_of_nonneg_left (lt.le.trans (min_le_right _ _)) (by linarith))) c0.le
    have k2 : c * ((G + 1) * (δ / (2 * (c * (G + 1))))) = δ / 2 := by field_simp
    linarith
  have pp : 0 < p := l0.trans_le lp
  -- the selected histories, with their chances counted anew
  set r : ℂ := (((√p)⁻¹ : ℝ) : ℂ) with hr
  have r2 : ‖r‖ ^ 2 = p⁻¹ := by rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt p0]
  have scale : ∀ F : J → Field κ W, ∑ j : S, ‖r • F j‖ ^ 2 = p⁻¹ * ∑ j ∈ S, ‖F j‖ ^ 2 := fun F => by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_smul, mul_pow, r2]
  have err : ∀ (F : J → Field κ W) (e : ℝ), 0 ≤ e → ∑ j, ‖F j‖ ^ 2 ≤ (e * (ε * √l)) ^ 2 → ∑ j : S, ‖r • F j‖ ^ 2 ≤ (e * ε) ^ 2 := fun F e e1 hF => by
    rw [scale, inv_mul_le_iff₀ pp]
    refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _).trans hF).trans ?_
    rw [← mul_assoc, mul_pow, Real.sq_sqrt l0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right lp (sq_nonneg _)
  have wav' : Waves f R U g N s T ε (fun j : S => r • χ j) (fun j => w j) (fun j => ρ j) := by
    refine ⟨fun j => wav.phases j, fun j => wav.strengths j, ?_, fun t t0 tT k hk => ?_, fun t t0 tT k hk => ?_, fun t t0 tT m hm => ?_⟩
    · rw [scale, inv_mul_cancel₀ pp.ne']
    · have := err (fun j => hand k (U t (χ j)) - (w j k * turn (-f k * t)) • U t (χ j)) 1 zero_le_one (by rw [one_mul]; exact wav.goes t t0 tT k hk)
      rw [one_mul] at this
      refine (Finset.sum_congr rfl fun j _ => ?_).trans_le this
      rw [map_smul, map_smul, smul_sub, smul_comm r]
    · have := err (fun j => dim k (N k) (U t (χ j)) - (ρ j k : ℂ) • U t (χ j)) 1 zero_le_one (by rw [one_mul]; exact wav.keeps t t0 tT k hk)
      rw [one_mul] at this
      refine (Finset.sum_congr rfl fun j _ => ?_).trans_le this
      rw [map_smul, map_smul, smul_sub, smul_comm r]
    · obtain ⟨μ, hμ⟩ := Lawstands.wave_laws cont g s fun j k => (ρ j k : ℂ) * w j k
      have := err (fun j => U t (χ j) - law f (μ j) t (χ j)) t t0 (wav.obeys t t0 tT μ hμ)
      refine (Finset.sum_congr rfl fun j _ => ?_).trans_le this
      rw [Lawstands.one_law (hm j) (hμ j), map_smul, map_smul, smul_sub]
  have has' : Has E (fun j : S => r • χ j) (fun j => q j) := ⟨fun j => has.unit j, fun j => by rw [map_smul, has.own]⟩
  have calm : Calm U E (fun j : S => r • χ j) T (p⁻¹ * (c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ)) := fun B b1 t t0 tT => by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (none B b1 t t0 tT) (inv_nonneg.mpr p0))
    have m : ∀ (x : Field κ W) t, mean U (r • x) (beside (E B)) t = ((p⁻¹ : ℝ) : ℂ) * mean U x (beside (E B)) t := fun x t => by
      rw [mean, mean, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, r2]
    rw [stir, change, ← Finset.sum_coe_sort S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [m, m, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr p0)]
  have k := all E R U g N S inferInstance _ _ _ _ hE feels hG cont start rate wav' has' _ calm
  have e : ∑ j : S, r₀ j * ‖r • χ j‖ ^ 2 = p⁻¹ * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 := by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [norm_smul, mul_pow, r2]; ring
  rw [e] at k
  have k' := mul_le_mul_of_nonneg_left k p0
  have a1 : p * (c * (p⁻¹ * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2)) = c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 := by field_simp
  have a2 : p * (p⁻¹ * (c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ) + δ / 2) = c * ∑ j ∈ S, r₀ j * ‖χ j‖ ^ 2 - δ + p * (δ / 2) := by field_simp
  rw [a1, a2] at k'
  nlinarith

end main

#print axioms Waves.weaker
#print axioms Waves.force_le
#print axioms wave_laws
#print axioms has_mean
#print axioms force_feels
#print axioms calm_rates
#print axioms body_light
#print axioms body_alone
#print axioms body_moves
#print axioms body_moves_in
end Eachbody
