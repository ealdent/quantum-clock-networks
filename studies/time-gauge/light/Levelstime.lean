import Askedbodies
import Commontime

/- **Bodies with infinitely many levels in strong light change in one common time.** This is `Commontime.one_time` for bodies whose levels need not be finite in number and whose energy need not be bounded, such as an atom in a box. For each body `b` a finite set `F b` of its levels is chosen. Take any state of light and bodies that never changes. There is a mixture of histories with one classical wave each. In each history every body either has a state of its own within its levels `F b`, or it is outside these levels (`Shared`). The histories in which a body is outside its levels have together at most the chance with which the body is outside them in the unchanging state. Take a body in which light of one frequency leaves no state within `F b` alone (`Leastlevels.Wakes`). In every selection of the histories in which this body is within its levels, some quantity of the body changes, by at least a fixed number times the strength with which the light acts on it in them (`levels_time`).

What is different from bodies with finitely many levels:

* For the quantities of a single body the histories show what the unchanging state shows only up to the chance that the body is outside its levels, and this is proven at the time zero only.
* It is not proven here that each body obeys its own Schrödinger equation in the histories at later times (`Commontime.goes_on`). The histories of the whole do obey the law with the classical wave (`Shared.follows`).
* The light is at least as strong in the histories as in the unchanging state (the second conclusion of `levels_time`). That it is equally strong is not proven here. -/
namespace Levelstime
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Populated (Moving)
open Friedmann (step)
open Anylight (might)
open Standstill Onlyeven Samepitch Bodylaw Eachbody Bodylight
open Manylevels Nearlevels Askedlevels Askedbodies Levelmoves

variable {κ : Type*} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {ι : β → Type*} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Bodies with levels that act on the same light and not on each other.** `E b` puts the quantities of the body `b` into the larger thing `W`. `R` is the law of `W` without the light, and `g k` is what everything in `W` does when it takes a quantum out of the wave `k`.

* `apart`: quantities of two bodies commute.
* `free`: without the light, the body `b` goes by its own law `P b`.
* `turns`: this law turns the level `u b n` with its energy `e b n`. The energies need not be bounded.
* `feels`: of all that acts on the light, only `a b k` acts on the body `b`. -/
structure Levelbodies (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (u : ∀ b, ι b → Q b) (e : ∀ b, ι b → ℝ) (a : ∀ b, κ → Q b →L[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (s : Finset κ) : Prop where
  inside : ∀ b, Inside (E b)
  apart : ∀ b b', b ≠ b' → ∀ X Y, E b X * E b' Y = E b' Y * E b X
  free : ∀ b, Free (E b) (P b) R
  turns : ∀ b, Turns (u b) (e b) (P b)
  cont : ∀ v, Continuous fun t => R t v
  begins : ∀ v, R 0 v = v
  feels : ∀ b, Feels (E b) (a b) g s

variable {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {u : ∀ b, ι b → Q b} {e : ∀ b, ι b → ℝ} {a : ∀ b, κ → Q b →L[ℂ] Q b} {f : κ → ℝ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {N : κ → ℕ} {s : Finset κ} {Φ : Field κ W} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {T ε : ℝ}

/-- **All bodies in one time, each within its levels or outside them.** This is how the histories `χ j` belong to the state `Φ`.

* `waves`: each history has one classical wave.
* `follows`: up to the time `T`, everything in `W` goes in each history by the law with this classical wave, up to `ε` in the mean square.
* `has`: if `inn j b` is true, the body `b` has the state `q j b` of its own in the history `j`, and this state lies within the levels `F b`.
* `outside`: if `inn j b` is false, the body `b` is outside the levels `F b` in the history `j`.
* `few`: the histories in which the body `b` is outside its levels have together at most the chance with which it is outside them in `Φ`.
* `shows`: for every quantity of a single body, the histories show together at the time zero what `Φ` shows, up to this chance.
* `strong`: the mean amplitude of each wave in the histories is its mean strength in `Φ`. -/
structure Shared (f : κ → ℝ) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (u : ∀ b, ι b → Q b) (F : ∀ b, Finset (ι b)) (N : κ → ℕ) (s : Finset κ) (Φ : Field κ W) (T ε : ℝ) {J : Type} [Fintype J] (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b) (inn : J → β → Bool) : Prop where
  waves : Waves f R U g N s T ε χ w ρ
  follows : ∀ t, 0 ≤ t → t ≤ T → ∀ m : J → ℝ → W ≃ₗᵢ[ℂ] W, (∀ j, Evolves R (m j) (drive g (fun k => -f k) s fun k => ρ j k * w j k)) → ∑ j, ‖U t (χ j) - law f (m j) t (χ j)‖ ^ 2 ≤ ε ^ 2
  has : ∀ b j, inn j b = true → ‖q j b‖ = 1 ∧ beside (E b (step (q j b) (q j b))) (χ j) = χ j ∧ within (u b) (F b) (q j b) = q j b
  outside : ∀ b j, inn j b = false → beside (E b (1 - within (u b) (F b))) (χ j) = χ j
  few : ∀ b, ∑ j ∈ Finset.univ.filter (fun j => inn j b = false), ‖χ j‖ ^ 2 ≤ ‖beside (κ := κ) (E b (1 - within (u b) (F b))) Φ‖ ^ 2 + ε
  shows : ∀ b X, ‖∑ j, ⟪χ j, beside (E b X) (χ j)⟫_ℂ - ⟪Φ, beside (E b X) Φ⟫_ℂ‖ ≤ (ε + 2 * √(‖beside (κ := κ) (E b (1 - within (u b) (F b))) Φ‖ ^ 2 + ε)) * ‖X‖
  strong : ∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε

omit [∀ b, CompleteSpace (Q b)] in
theorem Shared.weaker {F : ∀ b, Finset (ι b)} {q : J → ∀ b, Q b} {inn : J → β → Bool} {ε' : ℝ} (C : Shared f R U g E u F N s Φ T ε' χ w ρ q inn) (e0 : 0 ≤ ε') (le : ε' ≤ ε) : Shared f R U g E u F N s Φ T ε χ w ρ q inn where
  waves := C.waves.weaker le_rfl e0 le
  follows t t0 tT m hm := (C.follows t t0 tT m hm).trans (pow_le_pow_left₀ e0 le 2)
  has := C.has
  outside := C.outside
  few b := (C.few b).trans (add_le_add_left le _)
  shows b X := (C.shows b X).trans (mul_le_mul_of_nonneg_right (add_le_add le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add_left le _)) zero_le_two)) (norm_nonneg _))
  strong k hk := (C.strong k hk).trans le

/-- The numbers of `levels_change`. -/
theorem weigh {c G δ d D O A Y o I ch : ℝ} (c0 : 0 < c) (G0 : 0 ≤ G) (δ0 : 0 < δ) (dle : d * (c * (1 + G ^ 2) + G + 1) ≤ δ) (splt : D + O = A) (hO : O ≤ G * Y) (D0 : 0 ≤ D) (fw : Y ≤ o + d) (l : I ≤ G * A + d) (more : c * D - d < ch) :
    c / (G + 1) * (I - G ^ 2 * o) - δ < ch := by
  have G1 : 0 < G + 1 := by linarith
  have h1 : G * O ≤ G * (G * (o + d)) := mul_le_mul_of_nonneg_left (hO.trans (mul_le_mul_of_nonneg_left fw G0)) G0
  have h2 : G * A = G * D + G * O := by rw [← splt]; ring
  have hI : I - G ^ 2 * o ≤ G * D + (G ^ 2 + 1) * d := by nlinarith
  have s1 := mul_le_mul_of_nonneg_left hI c0.le
  have s2 := mul_lt_mul_of_pos_left more G1
  have s3 := mul_nonneg c0.le D0
  have s4 := mul_nonneg G0 δ0.le
  rw [div_mul_eq_mul_div, sub_lt_iff_lt_add, div_lt_iff₀ G1]
  nlinarith

/-- **Every history can be divided until every body has a state of its own within its levels, or is outside them.** The numbers are those of `Askeach.divide`. The assumption `str` is a conclusion of `Howstrong.moving_strong`. -/
theorem share [DecidableEq β] [Fintype β] (B : Levelbodies E P u e a R g s) (hu : ∀ b, Orthonormal ℂ (u b)) (F : ∀ b, Finset (ι b)) {G ε₁ ε₂ y η : ℝ} (T0 : 0 ≤ T) (e2 : 0 ≤ ε₂) (le2 : ε₂ ≤ ε₁) (y0 : 0 ≤ y) (hy : ε₁ ^ 2 + 2 * ε₁ ≤ y ^ 2) (n0 : 0 ≤ η) (hη : G * (2 * ε₁ + (ε₁ + y)) ≤ η) (he : η ≤ ε) (hs : 2 * T * η + 2 * T * ε₁ + ε₁ ≤ ε)
    (hU : Evolves (law f R) U fun _ => glow g N s) (hG : ∑ k ∈ s, ‖g k‖ ≤ G) (M₂ : Moving f R U g N s Φ T ε₂ χ w ρ) (str : ∀ k ∈ s, |∑ j, ρ j k * ‖χ j‖ ^ 2 - (⟪Φ, dim k (N k) Φ⟫_ℂ).re| ≤ ε₂) :
    ∃ (I : Type) (_ : Fintype I) (χ' : J × I → Field κ W) (q : J × I → ∀ b, Q b) (inn : J × I → β → Bool), Shared f R U g E u F N s Φ T ε χ' (fun x => w x.1) (fun x => ρ x.1) q inn ∧ ∀ j, ∑ i, ‖χ' (j, i)‖ ^ 2 = ‖χ j‖ ^ 2 := by
  classical
  have e1 : 0 ≤ ε₁ := e2.trans le2
  have h2 : ε₂ ≤ ε := by nlinarith [mul_nonneg T0 n0, mul_nonneg T0 e1]
  obtain ⟨I, _, ask⟩ := ask_levels (κ := κ) (W := W) hu B.inside B.apart F Finset.univ
  choose p q inn A using fun j => ask (χ j)
  obtain ⟨wav, fol⟩ := cut B.cont T0 e2 le2 y0 hy n0 hη he hs hU hG M₂ p fun j => (A j).full
  have start : ∀ x, U 0 x = x := fun x => (hU.start x).trans (Alwaysmoves.law_start B.begins x)
  -- the chance that a body is outside its levels, in the histories and in the state
  have outΦ : ∀ b, ∑ j, ‖beside (κ := κ) (E b (1 - within (u b) (F b))) (χ j)‖ ^ 2 ≤ ‖beside (κ := κ) (E b (1 - within (u b) (F b))) Φ‖ ^ 2 + ε₂ := fun b => by
    have k := M₂.shows 0 le_rfl T0 (E b (1 - within (u b) (F b)))
    have on : ∀ y : Field κ W, ⟪y, beside (E b (1 - within (u b) (F b))) y⟫_ℂ = ((‖beside (κ := κ) (E b (1 - within (u b) (F b))) y‖ ^ 2 : ℝ) : ℂ) := fun y => (outer_norm (hu b) ((B.inside b).next (κ := κ)) (F b) y).symm
    simp only [start, on] at k
    have k' : |∑ j, ‖beside (κ := κ) (E b (1 - within (u b) (F b))) (χ j)‖ ^ 2 - ‖beside (κ := κ) (E b (1 - within (u b) (F b))) Φ‖ ^ 2| ≤ ε₂ * ‖E b (1 - within (u b) (F b))‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      exact_mod_cast k
    have s1 : ‖E b (1 - within (u b) (F b))‖ ≤ 1 := ((B.inside b).small _).trans (without_small (hu b) (F b))
    have := (abs_le.mp k').2
    have := mul_le_mul_of_nonneg_left s1 e2
    linarith
  refine ⟨I, inferInstance, fun x => beside (p x.1 x.2) (χ x.1), fun x => q x.1 x.2, fun x => inn x.1 x.2, ⟨wav, fol, fun b x hx => (A x.1).own b (Finset.mem_univ b) x.2 hx, fun b x hx => (A x.1).out b (Finset.mem_univ b) x.2 hx, fun b => ?_, fun b X => ?_, fun k hk => ?_⟩, fun j => (A j).full (χ j)⟩
  · have e1 : ∑ x : J × I, ‖beside (κ := κ) (E b (1 - within (u b) (F b))) (beside (p x.1 x.2) (χ x.1))‖ ^ 2 = ∑ j, ‖beside (κ := κ) (E b (1 - within (u b) (F b))) (χ j)‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (A j).full (beside (κ := κ) (E b (1 - within (u b) (F b))) (χ j))]
      exact Finset.sum_congr rfl fun i _ => by rw [(A j).outer b]
    refine le_trans ?_ ((e1.le.trans (outΦ b)).trans (by linarith))
    refine (Finset.sum_le_sum fun x hx => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _)
    exact le_of_eq (by rw [(A x.1).out b (Finset.mem_univ b) x.2 (Finset.mem_filter.mp hx).2])
  · have k := M₂.shows 0 le_rfl T0 (E b X)
    simp only [start] at k
    obtain ⟨o, ho⟩ : ∃ o : ℝ, o = ‖beside (κ := κ) (E b (1 - within (u b) (F b))) Φ‖ ^ 2 := ⟨_, rfl⟩
    have e1 : ∀ j, ‖∑ i, ⟪beside (p j i) (χ j), beside (E b X) (beside (p j i) (χ j))⟫_ℂ - ⟪χ j, beside (E b X) (χ j)⟫_ℂ‖ ≤ 2 * ‖X‖ * (‖beside (κ := κ) (E b (1 - within (u b) (F b))) (χ j)‖ * ‖χ j‖) := fun j => (A j).shows b (Finset.mem_univ b) X
    have e3 : ∑ j, ‖beside (κ := κ) (E b (1 - within (u b) (F b))) (χ j)‖ * ‖χ j‖ ≤ √(o + ε₂) := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      rw [M₂.chances, Real.sqrt_one, mul_one, ho]
      exact Real.sqrt_le_sqrt (outΦ b)
    have sp : ∑ x : J × I, ⟪beside (p x.1 x.2) (χ x.1), beside (E b X) (beside (p x.1 x.2) (χ x.1))⟫_ℂ - ⟪Φ, beside (E b X) Φ⟫_ℂ = ∑ j, (∑ i, ⟪beside (p j i) (χ j), beside (E b X) (beside (p j i) (χ j))⟫_ℂ - ⟪χ j, beside (E b X) (χ j)⟫_ℂ) + (∑ j, ⟪χ j, beside (E b X) (χ j)⟫_ℂ - ⟪Φ, beside (E b X) Φ⟫_ℂ) := by
      rw [Fintype.sum_prod_type, Finset.sum_sub_distrib]
      ring
    rw [← ho]
    refine (le_of_eq (congrArg norm sp)).trans ((norm_add_le _ _).trans ?_)
    have h1 : ‖∑ j, (∑ i, ⟪beside (p j i) (χ j), beside (E b X) (beside (p j i) (χ j))⟫_ℂ - ⟪χ j, beside (E b X) (χ j)⟫_ℂ)‖ ≤ 2 * ‖X‖ * √(o + ε₂) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => e1 j).trans (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left e3 (by positivity)))
    have h3 : ε₂ * ‖E b X‖ ≤ ε₂ * ‖X‖ := mul_le_mul_of_nonneg_left ((B.inside b).small X) e2
    have h4 : √(o + ε₂) ≤ √(o + ε) := Real.sqrt_le_sqrt (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg X)
    have h6 := mul_le_mul_of_nonneg_right h2 (norm_nonneg X)
    linarith
  · have e : ∑ x : J × I, ρ x.1 k * ‖beside (p x.1 x.2) (χ x.1)‖ ^ 2 = ∑ j, ρ j k * ‖χ j‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ => by rw [← (A j).full (χ j), Finset.mul_sum]
    rw [e]
    exact (str k hk).trans h2

/-- **In every unchanging state, all bodies with levels in strong light change in one common time.** The light has finitely many waves that act, with positive frequencies. The body `b` has the levels `u b n` with the energies `e b n`. The levels can be infinitely many and the energies need not be bounded. The interactions `a b k` with the light are bounded. For each body a finite set `F b` of its levels is chosen. The bodies do not act on each other (`Levelbodies`). Everything together acts on the light with a strength of at most `G`.

Then there is a number `c b > 0` for each body with the following property. Choose an error `δ` and a time `T₀`. There are a time `T ≥ T₀` and a number `N₀` such that every state `Φ` of light and bodies that never changes, with waves measured in units of at least `N₀` quanta, is matched by finitely many histories `χ j` (`Shared`). They are a mixture, they do not add up to `Φ`:

* each history has one classical wave, with one phase and one amplitude for each wave of the light, for all bodies;
* in each history every body either has a state of its own within its levels `F b`, or it is outside these levels;
* the histories in which a body is outside its levels have together at most the chance with which the body is outside them in `Φ`;
* the light acts on each body in the histories at least as strongly as in `Φ` (`intensity`), up to the factor `G`.

Take a body `b` in which light with the frequency of the wave `i` leaves no state within `F b` alone (`Leastlevels.Wakes`). Then for every selection `S` of the histories in which this body is within its levels, some quantity of this body with a size of at most one changes. It changes by more than `c b` times the strength with which this light acts on the body in these histories (`might`).

All of this holds up to `δ`. The errors do not depend on the state. The number `c b` depends on the levels `F b`, and not on `δ`. -/
theorem levels_time [Fintype β] [DecidableEq β] [DecidableEq κ] (pos : ∀ k ∈ s, 0 < f k) (hu : ∀ b, Orthonormal ℂ (u b)) (total : ∀ b (x : Q b), (∀ n, ⟪u b n, x⟫_ℂ = 0) → x = 0) (e : ∀ b, ι b → ℝ) (a : ∀ b, κ → Q b →L[ℂ] Q b) (F : ∀ b, Finset (ι b)) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Levelbodies E P u e a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b) (inn : J → β → Bool), Shared f R U g E u F N s Φ T δ χ w ρ q inn ∧
        (∀ b v, intensity (E b) (a b) N s f v Φ ≤ G * ∑ j, might (a b) s f v (ρ j) (w j) * ‖χ j‖ ^ 2 + δ) ∧
        ∀ b, Leastlevels.Wakes (u b) (e b) (a b) s f (f i) (F b) → ∀ S : Finset J, (∀ j ∈ S, inn j b = true) → ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ c b * ∑ j ∈ S, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside (E b X)) t := by
  classical
  obtain ⟨γ, sp⟩ := spaced_there s pos
  -- one body at a time
  have each := fun (b : β) (wakes : Leastlevels.Wakes (u b) (e b) (a b) s f (f i) (F b)) => level_moves_in (W := W) sp (hu b) (total b) (e b) (a b) hi wakes G0 (aG b)
  refine ⟨fun b => if br : Leastlevels.Wakes (u b) (e b) (a b) s f (f i) (F b) then (each b br).choose else 1, fun b => ?_, fun δ δ0 T₀ => ?_⟩
  · dsimp only
    split_ifs with br
    · exact (each b br).choose_spec.1
    · exact one_pos
  have times : ∀ b, ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ br : Leastlevels.Wakes (u b) (e b) (a b) s f (f i) (F b), ∀ (E : (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (g : κ → W →L[ℂ] W) (N : κ → ℕ) (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → Q b),
      Inside E → Free E P R → Turns (u b) (e b) P → Feels E (a b) g s → ∑ k ∈ s, ‖g k‖ ≤ G → (∀ v, Continuous fun t => R t v) → (∀ x, U 0 x = x) → Waves f R U g N s T ε χ w ρ →
        ∀ S : Finset J, (∀ j ∈ S, ‖q j‖ = 1 ∧ beside (E (step (q j) (q j))) (χ j) = χ j ∧ within (u b) (F b) (q j) = q j) → ∃ B : Q b →L[ℂ] Q b, ‖B‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧ (each b br).choose * ∑ j ∈ S, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 - δ < change U χ S (beside (E B)) t := fun b => by
    by_cases br : Leastlevels.Wakes (u b) (e b) (a b) s f (f i) (F b)
    · obtain ⟨T, ε, T0, ε0, all⟩ := (each b br).choose_spec.2 δ δ0
      exact ⟨T, ε, T0, ε0, fun _ => all⟩
    · exact ⟨1, 1, one_pos, one_pos, fun br' => absurd br' br⟩
  choose Tb εb T0 ε0 all using times
  obtain ⟨ε, e0, eδ, le⟩ := Commontime.low ε0 δ0
  have ST : 0 ≤ ∑ b, Tb b := Finset.sum_nonneg fun b _ => (T0 b).le
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max T₀ 1 + ∑ b, Tb b := ⟨_, rfl⟩
  have T1 : 1 ≤ T := by rw [hT]; exact (le_max_right T₀ 1).trans (by linarith)
  have T' : 0 ≤ T := by linarith
  have TT : T₀ ≤ T := by rw [hT]; exact (le_max_left T₀ 1).trans (by linarith)
  have Tle : ∀ b, Tb b ≤ T := fun b => by
    have := Finset.single_le_sum (f := Tb) (fun b _ => (T0 b).le) (Finset.mem_univ b)
    rw [hT]
    linarith [le_max_right T₀ 1]
  have p1 := Ownfiner.fine_pos T' G0 e0
  obtain ⟨y, η, y0, hy, n0, hη, he, hs⟩ := Ownfiner.fine_works T' G0 e0
  have G4 : 0 < 1 + 4 * G ^ 2 := by positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (Ownfiner.fine T G ε) (ε / (1 + 4 * G ^ 2)) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; exact lt_min p1 (by positivity)
  have dl : (1 + 4 * G ^ 2) * d ≤ ε := by
    have := (le_div_iff₀ G4).mp (min_le_right (Ownfiner.fine T G ε) (ε / (1 + 4 * G ^ 2)))
    rw [← hd] at this
    linarith
  have df : d ≤ Ownfiner.fine T G ε := by rw [hd]; exact min_le_left _ _
  obtain ⟨N₀, there⟩ := Howstrong.moving_strong (κ := κ) (W := W) T' G0 d0
  refine ⟨T, TT, by linarith, N₀, fun E P R g U N Φ B hG hU one rest big => ?_⟩
  obtain ⟨J, _, χ, w, ρ, mov, str, _, lit⟩ := there f R U g N s Φ hU one rest big hG
  obtain ⟨I, _, χ', q, inn, C, sums⟩ := share B hu F T' d0.le df y0 hy n0 hη he hs hU hG mov str
  have start : ∀ x, U 0 x = x := fun x => (hU.start x).trans (Alwaysmoves.law_start B.begins x)
  refine ⟨J × I, inferInstance, χ', fun x => w x.1, fun x => ρ x.1, q, inn, C.weaker e0.le eδ, fun b v => ?_, fun b br S hS => ?_⟩
  · have l := Nostate.lit_le (B.inside b) hU mov T' d0.le G0 (aG b) v lit
    have e : ∑ x : J × I, might (a b) s f v (ρ x.1) (w x.1) * ‖χ' x‖ ^ 2 = ∑ j, ‖χ j‖ ^ 2 * ‖force (a b) s f v fun k => ρ j k * w j k‖ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      show ∑ i, might (a b) s f v (ρ j) (w j) * ‖χ' (j, i)‖ ^ 2 = _
      rw [← Finset.mul_sum, sums j, might, mul_comm]
    rw [e]
    linarith
  · obtain ⟨X, x1, t, t0, tT, more⟩ := all b br (E b) (P b) R U g N (J × I) inferInstance χ' _ _ (fun x => q x b) (B.inside b) (B.free b) (B.turns b) (B.feels b) hG B.cont start (C.waves.weaker (Tle b) e0.le (le b)) S (fun j hj => C.has b j (hS j hj))
    refine ⟨X, x1, t, t0, tT.trans (Tle b), ?_⟩
    dsimp only
    rw [dif_pos br]
    exact more

/-- **How much each body changes, in terms of the unchanging state.** The assumptions are those of `levels_time`. Take a body `b` in which light with the frequency of the wave `i` leaves no state within `F b` alone. In the histories in which this body is within its levels, some quantity of the body with a size of at most one changes by more than `c b` times the following number, up to `δ`: the intensity of this light at the body in `Φ`, less `G ^ 2` times the chance that the body is outside its levels in `Φ`. -/
theorem levels_change [Fintype β] [DecidableEq β] [DecidableEq κ] (pos : ∀ k ∈ s, 0 < f k) (hu : ∀ b, Orthonormal ℂ (u b)) (total : ∀ b (x : Q b), (∀ n, ⟪u b n, x⟫_ℂ = 0) → x = 0) (e : ∀ b, ι b → ℝ) (a : ∀ b, κ → Q b →L[ℂ] Q b) (F : ∀ b, Finset (ι b)) {i : κ} (hi : i ∈ s) {G : ℝ} (G0 : 0 ≤ G) (aG : ∀ b, ∑ k ∈ s, ‖a b k‖ ≤ G) :
    ∃ c : β → ℝ, (∀ b, 0 < c b) ∧ ∀ δ : ℝ, 0 < δ → ∀ T₀ : ℝ, ∃ T : ℝ, T₀ ≤ T ∧ 0 < T ∧ ∃ N₀ : ℕ, ∀ (E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)) (P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b) (R : ℝ → W ≃ₗᵢ[ℂ] W) (g : κ → W →L[ℂ] W) (U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W) (N : κ → ℕ) (Φ : Field κ W),
      Levelbodies E P u e a R g s → ∑ k ∈ s, ‖g k‖ ≤ G → (Evolves (law f R) U fun _ => glow g N s) → ‖Φ‖ = 1 → (∀ t, ∃ p : ℂ, U t Φ = p • Φ) → (∀ k ∈ s, N₀ ≤ N k) →
      ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → κ → ℂ) (ρ : J → κ → ℝ) (q : J → ∀ b, Q b) (inn : J → β → Bool), Shared f R U g E u F N s Φ T δ χ w ρ q inn ∧
        ∀ b, Leastlevels.Wakes (u b) (e b) (a b) s f (f i) (F b) → ∃ X : Q b →L[ℂ] Q b, ‖X‖ ≤ 1 ∧ ∃ t, 0 ≤ t ∧ t ≤ T ∧
          c b * (intensity (E b) (a b) N s f (f i) Φ - G ^ 2 * ‖beside (κ := κ) (E b (1 - within (u b) (F b))) Φ‖ ^ 2) - δ < change U χ (Finset.univ.filter fun j => inn j b = true) (beside (E b X)) t := by
  obtain ⟨c, c0, all⟩ := levels_time (W := W) pos hu total e a F hi G0 aG
  have G1 : 0 < G + 1 := by linarith
  refine ⟨fun b => c b / (G + 1), fun b => div_pos (c0 b) G1, fun δ δ0 T₀ => ?_⟩
  have cpos : ∀ b, 0 < c b * (1 + G ^ 2) + G + 1 := fun b => by have := c0 b; positivity
  obtain ⟨d, d0, dδ, dle⟩ := Commontime.low (e := fun b => δ / (c b * (1 + G ^ 2) + G + 1)) (fun b => div_pos δ0 (cpos b)) δ0
  obtain ⟨T, TT, T0, N₀, all⟩ := all d d0 T₀
  refine ⟨T, TT, T0, N₀, fun E P R g U N Φ B hG hU one rest big => ?_⟩
  obtain ⟨J, _, χ, w, ρ, q, inn, C, light, more⟩ := all E P R g U N Φ B hG hU one rest big
  refine ⟨J, inferInstance, χ, w, ρ, q, inn, C.weaker d0.le dδ, fun b br => ?_⟩
  obtain ⟨X, x1, t, t0, tT, more⟩ := more b br (Finset.univ.filter fun j => inn j b = true) fun j hj => (Finset.mem_filter.mp hj).2
  refine ⟨X, x1, t, t0, tT, ?_⟩
  have mG : ∀ j, might (a b) s f (f i) (ρ j) (w j) ≤ G := fun j => (Anylight.force_small (a b) (f i) (C.waves.force_le j)).trans (aG b)
  have m0 : ∀ j, 0 ≤ might (a b) s f (f i) (ρ j) (w j) := fun j => norm_nonneg _
  have l := light b (f i)
  have fw := C.few b
  have splt := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => inn j b = true) (fun j => might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2)
  simp only [Bool.not_eq_true] at splt
  have hO : ∑ j ∈ Finset.univ.filter (fun j => inn j b = false), might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 ≤ G * ∑ j ∈ Finset.univ.filter (fun j => inn j b = false), ‖χ j‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (mG j) (sq_nonneg _)
  have D0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => inn j b = true), might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 := Finset.sum_nonneg fun j _ => mul_nonneg (m0 j) (sq_nonneg _)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ j ∈ Finset.univ.filter (fun j => inn j b = true), might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨O, hO'⟩ : ∃ O : ℝ, O = ∑ j ∈ Finset.univ.filter (fun j => inn j b = false), might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ j, might (a b) s f (f i) (ρ j) (w j) * ‖χ j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ∑ j ∈ Finset.univ.filter (fun j => inn j b = false), ‖χ j‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = ‖beside (κ := κ) (E b (1 - within (u b) (F b))) Φ‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = intensity (E b) (a b) N s f (f i) Φ := ⟨_, rfl⟩
  obtain ⟨ch, hch⟩ : ∃ ch : ℝ, ch = change U χ (Finset.univ.filter fun j => inn j b = true) (beside (E b X)) t := ⟨_, rfl⟩
  rw [← hD, ← hO', ← hA] at splt
  rw [← hO', ← hY] at hO
  rw [← hD] at D0
  rw [← hY, ← ho] at fw
  rw [← hI, ← hA] at l
  rw [← hD, ← hch] at more
  dsimp only
  rw [← hI, ← ho, ← hch]
  exact weigh (c0 b) G0 δ0 ((le_div_iff₀ (cpos b)).mp (dle b)) splt hO D0 fw l more

#print axioms Shared.weaker
#print axioms weigh
#print axioms share
#print axioms levels_time
#print axioms levels_change
end Levelstime
