import Silent
import Upright
import Wakes
import Haze

/- **Behind a haze wider than half a unit every recipe gives a state.** Recipes average products of the metric at several instants. If the whole recipe is blurred in time by more than half a unit, then it can be applied to empty space, whatever the recipe is. If it is blurred by less and leaves out a stretch of time, it gives nothing but a number. -/
namespace Behind
open Swaps Mirror Weave Entries Relations Conjugate Nearby Glide Upright Strike Wakes Trains Plans Strip
open Carry (plain)
open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {ε : ℝ}

/-- The point at the height `t` on the line `ε`. -/
noncomputable def upon (e : 1 / 2 < ε) (t : ℝ) : Right := ⟨ε + t * Complex.I, by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]; linarith⟩

theorem upon_re (e : 1 / 2 < ε) (t : ℝ) : (upon e t).1.re = ε := by simp [upon]

theorem upon_continuous (e : 1 / 2 < ε) : Continuous (upon e) := Continuous.subtype_mk (by fun_prop) _

/-- On an imaginary line there is no pole. -/
theorem no_pole (x : ℝ) : ((x : ℂ) * Complex.I) ^ 2 - 1 ≠ 0 := by
  rw [mul_pow, Complex.I_sq]
  have : ((x : ℂ) ^ 2 * -1 - 1) = ((-(x ^ 2 + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact Complex.ofReal_ne_zero.mpr (by nlinarith [sq_nonneg x])

theorem apart (e : 1 / 2 < ε) (t : Fin n → ℝ) (i : Fin n) : -(upon e (t i)).1 ∈ free fun j => upon e (t j) := fun j => by
  have : -(upon e (t i)).1 + (upon e (t j)).1 = ((t j - t i : ℝ) : ℂ) * Complex.I := by
    show -((ε : ℂ) + t i * Complex.I) + (ε + t j * Complex.I) = _
    push_cast
    ring
  rw [this]
  exact no_pole _

/-- The products applied to empty space have all their waves on one line. -/
theorem wakes_lined (e : 1 / 2 < ε) (l : List (Fin n)) (B : Row n) : Lined ε Set.univ fun t : Fin n → ℝ => wakes (fun j => upon e (t j)) l B := by
  induction l with
  | nil => exact Lined.bare
  | cons j l ih =>
    have c : Continuous fun t : Fin n → ℝ => upon e (t j) := (upon_continuous e).comp (continuous_apply j)
    have m : Continuous fun t : Fin n → ℝ => -(upon e (t j)).1 := (continuous_subtype_val.comp c).neg
    have r : ∀ t : Fin n → ℝ, (-(upon e (t j)).1).re = -ε := fun t => by rw [Complex.neg_re, upon_re]
    simp only [wakes, strike_apply]
    exact ((ih.wipe e _ true m (Or.inr r)).put (Set.mem_univ _) c (fun t => upon_re e _) _ true).add ((ih.wipe e _ false m (Or.inr r)).put (Set.mem_univ _) c (fun t => upon_re e _) _ false)

/-- **The state that the product of the metric at the instants `t` leaves in empty space**, behind a haze `ε`. -/
noncomputable def wake (e : 1 / 2 < ε) (l : List (Fin n)) (t : Fin n → ℝ) (B : Row n) : Space := into (state (bar facing (wakes (fun j => upon e (t j)) l B)))

theorem wake_continuous (e : 1 / 2 < ε) (l : List (Fin n)) (B : Row n) : Continuous fun t => wake e l t B := state_continuous (wakes_lined e l B).smooth.bar

/-- **Its length is bounded**, wherever the instants are. -/
theorem wake_bounded (e : 1 / 2 < ε) (l : List (Fin n)) : ∃ C, ∀ t B, ‖wake e l t B‖ ≤ C := by
  have one : ∀ B, ∃ C, ∀ t, ‖wake e l t B‖ ≤ C := fun B => by
    obtain ⟨C, hC⟩ := (wakes_lined e l B).length e
    refine ⟨C, fun t => le_trans (le_of_eq ?_) (hC t)⟩
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [wake, length_sq, length_sq, bar_bar facing_facing, meet_comm]
  choose C hC using one
  exact ⟨∑ B, |C B|, fun t B => (hC B t).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun B => |C B|) (fun B _ => abs_nonneg _) (Finset.mem_univ B)))⟩

theorem look_shift (l : List (Fin n)) (θ : Fin n → ℂ) (V : Sheet n) (c : ℂ) (w : Script) : look l (fun j => c + θ j) V w = look l θ V (shiftBy c w) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨⟨z, a⟩, b⟩ := p
    show chain (fun j => z + (c + θ j)) l a b (look l _ V w) = chain (fun j => z + c + θ j) l a b (look l θ V (shiftBy c w))
    rw [ih]
    simp only [add_assoc]

/-- **What waves see of this state** is what they see of the product of the metric, with all points moved by `ε`. -/
theorem wake_sees (e : 1 / 2 < ε) (l : List (Fin n)) (nd : l.Nodup) (t : Fin n → ℝ) (B : Row n) (w : Word Place) :
    ⟪wake e l t B, into (state (word w))⟫_ℂ = look l (times t) (mean (times t) l) (shiftBy ε (plain w)) B := by
  have m : mean (fun j => (upon e (t j)).1) l = mean (times t) l := mean_same l fun i _ j _ => by
    show ((ε : ℂ) + t i * Complex.I) - (ε + t j * Complex.I) = t i * Complex.I - t j * Complex.I
    ring
  refine (into.inner_map_map _ _).trans ?_
  show product (back (state (bar facing (wakes (fun j => upon e (t j)) l B)))) (state (word w)) = _
  rw [back_state, bar_bar facing_facing, product_state]
  rw [meet_wakes (apart e t) l nd w B, m]
  exact congrFun (look_shift l (times t) _ ε (plain w)) B

theorem clear_line (x y : ℝ) : Clear 1 (x * Complex.I - y * Complex.I) := by
  constructor
  · refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    simp
  · refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    simp

/-- The mean values are bounded for real instants. -/
theorem mean_small (t : Fin n → ℝ) (l : List (Fin n)) (B : Row n) : ‖mean (times t) l B‖ ≤ swell 1 ^ (l.length * l.length) := by
  have big := swell_one one_pos
  induction l generalizing B with
  | nil => simp [mean]
  | cons j l ih =>
    refine (chain_small one_pos (fun i => clear_line (t i) (t j)) ih l _ _ B).trans ?_
    rw [← pow_add, List.length_cons]
    exact pow_le_pow_right₀ big (by nlinarith)

theorem mean_measurable (l : List (Fin n)) (B : Row n) : Measurable fun t : Fin n → ℝ => mean (times t) l B := by
  induction l generalizing B with
  | nil => exact measurable_const
  | cons j l ih =>
    have c : ∀ i, Measurable fun t : Fin n → ℝ => times t i := fun i => (Complex.measurable_ofReal.comp (measurable_pi_apply i)).mul_const _
    exact chain_measurable (f := fun (t : Fin n → ℝ) i => times t i - times t j) (fun i => (c i).sub (c j)) ih l _ _ B

/-- The plan is one for the metric: `V` are the mean values of its products in empty space. -/
def True {p q : ℝ} (A : Plan p q) : Prop := ∀ n t, A.V n t = mean (times t) (A.order n)

/-- **Every finite recipe is a plan**: any measures for the instants, any integrable weights, any order. -/
noncomputable def finite {p q : ℝ} (μ : ∀ n, Measure (Fin n → ℝ)) (G : ∀ n, (Fin n → ℝ) → Row n → ℂ) (order : ∀ n, List (Fin n)) (nodup : ∀ n, (order n).Nodup) (int : ∀ n B, Integrable (fun t => G n t B) (μ n))
    (gap : ∀ n t, (∃ j, t j ∈ Ioo p q) → G n t = 0) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, G n t = 0) : Plan p q where
  μ := μ
  G := G
  V n t := mean (times t) (order n)
  order := order
  nodup := nodup
  int := int
  seen n B := mean_measurable _ B
  limit n := swell 1 ^ ((order n).length * (order n).length)
  under n t B := mean_small t _ B
  gap := gap
  tame k := summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
    simp [few n (not_lt.mp fun h => hn (Finset.mem_range.mpr h))]

variable {p q : ℝ}

/-- The part with `n` instants. -/
noncomputable def pile (e : 1 / 2 < ε) (A : Plan p q) (n : ℕ) : Space := ∫ t, ∑ B, conj (A.G n t B) • wake e (A.order n) t B ∂A.μ n

theorem pile_integrable (e : 1 / 2 < ε) (A : Plan p q) {n : ℕ} {C : ℝ} (hC : ∀ t B, ‖wake e (A.order n) t B‖ ≤ C) (B : Row n) : Integrable (fun t => conj (A.G n t B) • wake e (A.order n) t B) (A.μ n) := by
  have i : Integrable (fun t => conj (A.G n t B)) (A.μ n) := by
    refine (A.int n B).norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable (A.int n B).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [RCLike.norm_conj]
  refine (i.norm.mul_const C).mono' (i.aestronglyMeasurable.smul (wake_continuous e _ B).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC t B) (norm_nonneg _)

theorem pile_small (e : 1 / 2 < ε) (A : Plan p q) {n : ℕ} {C : ℝ} (hC : ∀ t B, ‖wake e (A.order n) t B‖ ≤ C) : ‖pile e A n‖ ≤ (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * C := by
  refine (norm_integral_le_of_norm_le (g := fun t => ∑ B, ‖A.G n t B‖ * C) (integrable_finset_sum _ fun B _ => (A.int n B).norm.mul_const C) (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
    rw [norm_smul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hC t B) (norm_nonneg _)
  · rw [integral_finset_sum _ fun B _ => (A.int n B).norm.mul_const _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun B _ => integral_mul_const _ _

theorem pile_sees (e : 1 / 2 < ε) (A : Plan p q) (true : True A) {n : ℕ} {C : ℝ} (hC : ∀ t B, ‖wake e (A.order n) t B‖ ≤ C) (w : Word Place) : ⟪pile e A n, into (state (word w))⟫_ℂ = part A n (shiftBy ε (plain w)) := by
  rw [← inner_conj_symm, pile, ← integral_inner (integrable_finset_sum _ fun B _ => pile_integrable e A hC B), ← integral_conj, part]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [inner_conj_symm, sum_inner]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [inner_smul_left, Complex.conj_conj, wake_sees e _ (A.nodup n) t B w, true n t]

/-- **Behind a haze wider than half a unit every recipe gives a state.** For every order of the products there are bounds `K`, one for each number of instants. Take any plan `A` for the metric with these orders. If it has infinitely many terms, their weights have to fall fast enough to beat `K`. Then there is a state whose overlaps with all waves are what `A` gives behind the haze. -/
theorem behind (e : 1 / 2 < ε) (order : ∀ n, List (Fin n)) : ∃ K : ℕ → ℝ, ∀ {p q : ℝ} (A : Plan p q), A.order = order → True A → (Summable fun n => (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * K n) →
    ∃ Ψ : Space, ∀ w : Word Place, ⟪Ψ, into (state (word w))⟫_ℂ = value A (shiftBy ε (plain w)) := by
  choose K hK using fun n => wake_bounded e (order n)
  refine ⟨K, fun A o true sum => ?_⟩
  subst o
  have s : Summable fun n => pile e A n := Summable.of_norm_bounded sum fun n => pile_small e A (hK n)
  refine ⟨∑' n, pile e A n, fun w => ?_⟩
  have h := (innerSL ℂ (into (state (word w)))).map_tsum s
  rw [← inner_conj_symm]
  refine (congrArg conj h).trans ?_
  rw [Complex.conj_tsum, value]
  refine tsum_congr fun n => ?_
  rw [innerSL_apply, inner_conj_symm]
  exact pile_sees e A true (hK n) w

/-- The same for finite recipes, without any condition on the weights. -/
theorem behind_finite (e : 1 / 2 < ε) (A : Plan p q) (true : True A) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, A.G n t = 0) : ∃ Ψ : Space, ∀ w : Word Place, ⟪Ψ, into (state (word w))⟫_ℂ = value A (shiftBy ε (plain w)) := by
  obtain ⟨K, hK⟩ := behind e A.order
  refine hK A rfl true (summable_of_ne_finset_zero (s := Finset.range N) fun n hn => ?_)
  simp [few n (not_lt.mp fun h => hn (Finset.mem_range.mpr h))]

/-- For waves far to the right, what a plan sees is a bounded and smooth function if the whole plan is moved in time by `ζ`, where `ζ` may be complex. -/
theorem moved (A : Plan p q) (w : Word Place) (hw : ∀ l ∈ w, 1 < l.1.1.1.re) : ∃ δ > 0, DifferentiableOn ℂ (fun ζ : ℂ => value A (shiftBy (-(ζ * Complex.I)) (plain w))) {ζ | -δ < ζ.im} ∧ ∃ C, ∀ ζ : ℂ, 0 ≤ ζ.im → ‖value A (shiftBy (-(ζ * Complex.I)) (plain w))‖ ≤ C := by
  obtain ⟨δ, d0, hδ⟩ : ∃ δ > 0, ∀ l ∈ w, 1 + 2 * δ ≤ l.1.1.1.re := by
    induction w with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons l w ih =>
      obtain ⟨δ, d0, h⟩ := ih fun l' hl => hw l' (List.mem_cons_of_mem _ hl)
      have hl := hw l List.mem_cons_self
      refine ⟨min δ ((l.1.1.1.re - 1) / 2), lt_min d0 (by linarith), fun l' hl' => ?_⟩
      rcases List.mem_cons.mp hl' with rfl | h'
      · linarith [min_le_right δ ((l'.1.1.1.re - 1) / 2)]
      · linarith [min_le_left δ ((l.1.1.1.re - 1) / 2), h l' h']
  have safe : ∀ ζ : ℂ, -δ < ζ.im → Safe p q δ (shiftBy (-(ζ * Complex.I)) (plain w)) := fun ζ hζ l hl t _ => by
    obtain ⟨l', h1, rfl⟩ := List.mem_map.mp hl
    obtain ⟨l'', h2, rfl⟩ := List.mem_map.mp h1
    have a := hδ l'' h2
    have r : (l''.1.1.1 + -(ζ * Complex.I) + t * Complex.I).re = l''.1.1.1.re + ζ.im := by simp
    constructor
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      show δ ≤ |(l''.1.1.1 + -(ζ * Complex.I) + t * Complex.I - 1).re|
      rw [Complex.sub_re, r, Complex.one_re]
      exact le_trans (by linarith) (le_abs_self _)
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      show δ ≤ |(l''.1.1.1 + -(ζ * Complex.I) + t * Complex.I + 1).re|
      rw [Complex.add_re, r, Complex.one_re]
      exact le_trans (by linarith) (le_abs_self _)
  let g : Path := (plain w).map fun p => ((fun ζ => p.1.1 + -(ζ * Complex.I), p.1.2), p.2)
  have ge : ∀ ζ, along g ζ = shiftBy (-(ζ * Complex.I)) (plain w) := fun ζ => by rw [Plans.along, List.map_map]; rfl
  have open' : IsOpen {ζ : ℂ | -δ < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨δ, d0, fun ζ hζ => ?_, ∑' n, (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * ((swell δ ^ (plain w).length) ^ n * A.limit n), fun ζ hζ => ?_⟩
  · obtain ⟨σ, σ0, hσ⟩ := Metric.isOpen_iff.mp open' ζ hζ
    have := value_path (A := A) (g := g) (y := ζ) σ0 d0 (fun l hl => ?_) fun u hu => ?_
    · simp only [ge] at this
      exact this.differentiableWithinAt
    · obtain ⟨l', _, rfl⟩ := List.mem_map.mp hl
      fun_prop
    · rw [ge]
      exact safe u (hσ hu)
  · have := value_small (A := A) d0 (safe ζ (by linarith))
    rwa [show (shiftBy (-(ζ * Complex.I)) (plain w)).length = (plain w).length from List.length_map _] at this

/-- **What the haze means.** For waves far to the right, to move their points by `ε` is the same as to move the whole recipe in time by `s` and to average over `s` with the haze of width `ε`. -/
theorem through_haze (e0 : 0 < ε) (A : Plan p q) (w : Word Place) (hw : ∀ l ∈ w, 1 < l.1.1.1.re) : ∫ s : ℝ, (Haze.haze ε 0 s : ℂ) * value A (shiftBy (-(s * Complex.I)) (plain w)) = value A (shiftBy ε (plain w)) := by
  obtain ⟨δ, d0, smooth, C, bound⟩ := moved A w hw
  have h := Haze.poisson d0 smooth bound e0 0
  refine h.trans ?_
  show value A (shiftBy (-(((0 : ℝ) + ε * Complex.I) * Complex.I)) (plain w)) = _
  congr 2
  rw [Complex.ofReal_zero, zero_add, mul_assoc, Complex.I_mul_I]
  ring

/-- **Half a unit is the limit for every recipe.** Let `A` be a finite recipe for the metric that leaves out some stretch of time. Behind a haze wider than half a unit it gives a state. Behind a thinner haze, or none, it and its adjoint give states only if they are multiples of empty space. -/
theorem half (A : Plan p q) (true : True A) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, A.G n t = 0) (pq : p < q) :
    (1 / 2 < ε → ∃ Ψ : Space, ∀ w : Word Place, ⟪Ψ, into (state (word w))⟫_ℂ = value A (shiftBy ε (plain w))) ∧
    (0 ≤ ε → ε < 1 / 2 → ∀ Ψ Φ : Space, (∀ w : Word Place, ⟪Ψ, into (state (word w))⟫_ℂ = value A (shiftBy ε (plain w))) → (∀ w : Word Place, ⟪Φ, into (state (word w))⟫_ℂ = value (adj A) (shiftBy ε (plain w))) → Ψ = conj (value A []) • into Glide.empty) :=
  ⟨fun e => behind_finite e A true N few, fun e0 e1 Ψ Φ h h' => Silent.silent_haze e0 e1 pq A 0 Ψ Φ (fun w _ => h w) fun w _ => h' w⟩

#print axioms upon_re
#print axioms upon_continuous
#print axioms no_pole
#print axioms apart
#print axioms wakes_lined
#print axioms wake_continuous
#print axioms wake_bounded
#print axioms look_shift
#print axioms wake_sees
#print axioms clear_line
#print axioms mean_small
#print axioms mean_measurable
#print axioms pile_integrable
#print axioms pile_small
#print axioms pile_sees
#print axioms behind
#print axioms behind_finite
#print axioms moved
#print axioms through_haze
#print axioms half
end Behind
