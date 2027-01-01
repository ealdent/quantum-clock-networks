import Scattered
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/- **At large scales empty space is sharp.** Take any finite recipe for the metric, and keep the haze. Stretch all its instants by a factor. When the factor grows, the state that the recipe makes out of empty space goes over into empty space times a number, and the number is the one for flat space. So the geometry has no uncertainty left there. -/
namespace Large
open Swaps Mirror Weave Entries Relations Conjugate Nearby Glide Upright Strike Wakes Trains Plans Behind Scattered
open Carry (plain)
open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {ε : ℝ}

/-- What the product is in flat space. -/
def flat (l : List (Fin n)) (B : Row n) : ℂ := (l.map fun j => if (B j).1 = (B j).2 then (1 : ℂ) else 0).prod

theorem flat_real (l : List (Fin n)) (B : Row n) : conj (flat l B) = flat l B := by
  induction l with
  | nil => simp [flat]
  | cons j l ih =>
    rw [flat, List.map_cons, List.prod_cons, map_mul]
    refine congrArg₂ _ ?_ ih
    split_ifs <;> simp

theorem grows (w : ℂ) {c : ℝ} (hc : c ≠ 0) : Tendsto (fun a : ℝ => ‖w + ((a * c : ℝ) : ℂ) * Complex.I‖) atTop atTop := by
  refine tendsto_atTop_mono (fun a => ?_) (tendsto_atTop_add_const_right atTop (-‖w‖) (tendsto_id.atTop_mul_const (abs_pos.mpr hc)))
  have h := norm_sub_norm_le (((a * c : ℝ) : ℂ) * Complex.I) (-w)
  rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, add_comm (_ * Complex.I)] at h
  have : a * |c| ≤ |a| * |c| := mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg c)
  show a * |c| + -‖w‖ ≤ _
  linarith

/-- The waves of the stretched instants of a list. -/
def heights (e : 1 / 2 < ε) (l : List (Fin n)) (t : Fin n → ℝ) : Set (ℝ → Right) := {z | ∃ i ∈ l, z = fun a => upon e (a * t i)}

theorem wakes_in (e : 1 / 2 < ε) {Z : Set (ℝ → Right)} (l : List (Fin n)) (t : Fin n → ℝ) (h : ∀ i ∈ l, (fun a => upon e (a * t i)) ∈ Z) (B : Row n) : Lined ε Z fun a : ℝ => wakes (fun j => upon e (a * t j)) l B := by
  induction l with
  | nil => exact Lined.bare
  | cons j l ih =>
    have c : Continuous fun a : ℝ => upon e (a * t j) := (upon_continuous e).comp (continuous_id.mul continuous_const)
    have m : Continuous fun a : ℝ => -(upon e (a * t j)).1 := (continuous_subtype_val.comp c).neg
    have r : ∀ a : ℝ, (-(upon e (a * t j)).1).re = -ε := fun a => by rw [Complex.neg_re, upon_re]
    have hl := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have hj := h j List.mem_cons_self
    simp only [wakes, strike_apply]
    exact ((hl.wipe e _ true m (Or.inr r)).put hj c (fun a => upon_re e _) _ true).add ((hl.wipe e _ false m (Or.inr r)).put hj c (fun a => upon_re e _) _ false)

/-- **At large scales the mean values are those of flat space.** -/
theorem mean_far (e : 1 / 2 < ε) (l : List (Fin n)) (nd : l.Nodup) (t : Fin n → ℝ) (inj : Function.Injective t) (B : Row n) : Tendsto (fun a : ℝ => close (wakes (fun j => upon e (a * t j)) l B)) atTop (𝓝 (flat l B)) := by
  induction l with
  | nil => simp [wakes, flat]
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    have c : Continuous fun a : ℝ => upon e (a * t j) := (upon_continuous e).comp (continuous_id.mul continuous_const)
    have m : Continuous fun a : ℝ => -(upon e (a * t j)).1 := (continuous_subtype_val.comp c).neg
    have p := (past (F := atTop) e (wakes_in e (Z := heights e l t) l t (fun i hi => ⟨i, hi, rfl⟩) B) m (Or.inr fun a => by rw [Complex.neg_re, upon_re]) (fun z hz => ?_) (B j).1 (B j).2).close e
    · have := p.add ((ih h2).const_mul (if (B j).1 = (B j).2 then 1 else 0 : ℂ))
      rw [zero_add] at this
      refine (this.congr fun a => ?_).trans (le_of_eq (by rw [flat, flat, List.map_cons, List.prod_cons]))
      rw [map_add, map_smul, smul_eq_mul, wakes, strike_apply, map_add, close_put, close_put]
      cases (B j).2 <;> simp
    · obtain ⟨i, hi, rfl⟩ := hz
      have ne : t i - t j ≠ 0 := sub_ne_zero.mpr fun h => h1 (by rwa [← inj h])
      refine (grows 0 ne).congr fun a => congrArg norm ?_
      show 0 + ((a * (t i - t j) : ℝ) : ℂ) * Complex.I = -((ε : ℂ) + ((a * t j : ℝ) : ℂ) * Complex.I) + (ε + ((a * t i : ℝ) : ℂ) * Complex.I)
      push_cast
      ring

/-- **At large scales two products do not see each other**, if they have no instant in common. -/
theorem wake_far (e : 1 / 2 < ε) (l l' : List (Fin n)) (nd : l.Nodup) (nd' : l'.Nodup) (t t' : Fin n → ℝ) (inj : Function.Injective t) (inj' : Function.Injective t') (ne : ∀ i j, t i ≠ t' j) (B B' : Row n) :
    Tendsto (fun a : ℝ => ⟪wake e l (fun j => a * t j) B, wake e l' (fun j => a * t' j) B'⟫_ℂ) atTop (𝓝 (flat l B * flat l' B')) := by
  have s := split (F := (atTop : Filter ℝ)) e (wakes_in e (Z := heights e l' t') l' t' (fun i hi => ⟨i, hi, rfl⟩) B') (wakes_in e (Z := heights e l t) l t (fun i hi => ⟨i, hi, rfl⟩) B) fun z hz z' hz' => by
    obtain ⟨i, _, rfl⟩ := hz
    obtain ⟨k, _, rfl⟩ := hz'
    refine (grows (2 * ε) (sub_ne_zero.mpr (ne k i))).congr fun a => congrArg norm ?_
    show 2 * (ε : ℂ) + ((a * (t k - t' i) : ℝ) : ℂ) * Complex.I = conj ((ε : ℂ) + ((a * t' i : ℝ) : ℂ) * Complex.I) + (ε + ((a * t k : ℝ) : ℂ) * Complex.I)
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have q := s.add (((Complex.continuous_conj.tendsto _).comp (mean_far e l' nd' t' inj' B')).mul (mean_far e l nd t inj B))
  rw [zero_add, flat_real, mul_comm] at q
  refine q.congr fun a => ?_
  refine Eq.trans ?_ (into.inner_map_map _ _).symm
  show _ = product (back (state (bar facing (wakes (fun j => upon e (a * t j)) l B)))) (state (bar facing (wakes (fun j => upon e (a * t' j)) l' B')))
  rw [back_state, bar_bar facing_facing, product_state, meet_comm]
  simp only [Function.comp_apply]
  ring

/-- The overlap with empty space. -/
theorem wake_empty (e : 1 / 2 < ε) (l : List (Fin n)) (t : Fin n → ℝ) (B : Row n) : ⟪wake e l t B, into empty⟫_ℂ = close (wakes (fun j => upon e (t j)) l B) := by
  refine (into.inner_map_map _ _).trans ?_
  show product (back (state (bar facing (wakes (fun j => upon e (t j)) l B)))) (state bare) = _
  rw [back_state, bar_bar facing_facing, product_state, meet_comm, meet_bare]

/-- No instant is preferred: two instants of the recipe, or of two copies of it, agree only by an exception that does not count. -/
def Loose (μ : Measure (Fin n → ℝ)) : Prop := (∀ᵐ t ∂μ, Function.Injective t) ∧ ∀ᵐ t ∂μ, ∀ᵐ t' ∂μ, ∀ i j, t i ≠ t' j

/-- Every measure with a density is of this kind. -/
theorem loose {μ : Measure (Fin n → ℝ)} (h : μ ≪ volume) : Loose μ := by
  have line : ∀ (i j : Fin n) (c d : ℝ), (i = j → c + d ≠ 0) → c ≠ 0 → ∀ x : ℝ, ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)), c * t i + d * t j ≠ x := fun i j c d hij hc x => by
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := c • LinearMap.proj i + d • LinearMap.proj j
    have LL : ∀ t, L t = c * t i + d * t j := fun t => rfl
    by_cases hx : ∃ t₀, L t₀ = x
    · obtain ⟨t₀, h₀⟩ := hx
      have nz : LinearMap.ker L ≠ ⊤ := fun top => by
        have := LinearMap.mem_ker.mp (top ▸ Submodule.mem_top : (Pi.single i 1 : Fin n → ℝ) ∈ LinearMap.ker L)
        rw [LL, Pi.single_eq_same, mul_one] at this
        by_cases e : i = j
        · rw [← e, Pi.single_eq_same, mul_one] at this
          exact hij e this
        · rw [Pi.single_eq_of_ne (Ne.symm e), mul_zero, add_zero] at this
          exact hc this
      have z := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) (LinearMap.ker L) nz
      have z' : (volume : Measure (Fin n → ℝ)) ((fun t => t + -t₀) ⁻¹' (LinearMap.ker L : Set (Fin n → ℝ))) = 0 := by rw [measure_preimage_add_right, z]
      rw [ae_iff]
      refine measure_mono_null (fun t ht => ?_) z'
      have ht : c * t i + d * t j = x := not_not.mp ht
      show L (t + -t₀) = 0
      rw [map_add, map_neg, LL, ht, h₀, add_neg_cancel]
    · exact Eventually.of_forall fun t ht => hx ⟨t, ht⟩
  constructor
  · have : ∀ᵐ t ∂(volume : Measure (Fin n → ℝ)), ∀ i j, i ≠ j → t i ≠ t j := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      by_cases ij : i = j
      · exact Eventually.of_forall fun t h => absurd ij h
      · filter_upwards [line i j 1 (-1) (fun h => absurd h ij) one_ne_zero 0] with t ht _ e
        exact ht (by rw [e]; ring)
    filter_upwards [h this] with t ht i j e
    exact not_not.mp fun ij => ht i j ij e
  · refine Eventually.of_forall fun t => ?_
    have : ∀ᵐ t' ∂(volume : Measure (Fin n → ℝ)), ∀ i j, t i ≠ t' j := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => by
      filter_upwards [line j j 1 0 (fun _ => by norm_num) one_ne_zero (t i)] with t' ht e
      exact ht (by rw [e]; ring)
    exact h this

variable {p q : ℝ}

/-- What a plan gives in flat space, for `n` instants. -/
noncomputable def still (A : Plan p q) (n : ℕ) : ℂ := ∫ t, ∑ B, A.G n t B * flat (A.order n) B ∂A.μ n

/-- The part with `n` instants, if all of them are stretched by the factor `a`. -/
noncomputable def far (e : 1 / 2 < ε) (A : Plan p q) (n : ℕ) (a : ℝ) : Space := ∫ t, ∑ B, conj (A.G n t B) • wake e (A.order n) (fun j => a * t j) B ∂A.μ n

theorem stretch_continuous (a : ℝ) : Continuous fun (t : Fin n → ℝ) j => a * t j := by fun_prop

theorem wake_stretched (e : 1 / 2 < ε) (l : List (Fin n)) (a : ℝ) (B : Row n) : Continuous fun t : Fin n → ℝ => wake e l (fun j => a * t j) B := (wake_continuous e l B).comp (stretch_continuous a)

section one
variable (e : 1 / 2 < ε) (A : Plan p q) {n : ℕ} {C : ℝ} (hC : ∀ t B, ‖wake e (A.order n) t B‖ ≤ C)
include hC

theorem far_integrable (a : ℝ) (B : Row n) : Integrable (fun t => conj (A.G n t B) • wake e (A.order n) (fun j => a * t j) B) (A.μ n) := by
  refine ((A.int n B).norm.mul_const C).mono' ((Complex.continuous_conj.comp_aestronglyMeasurable (A.int n B).aestronglyMeasurable).smul (wake_stretched e _ a B).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  rw [norm_smul, RCLike.norm_conj]
  exact mul_le_mul_of_nonneg_left (hC _ B) (norm_nonneg _)

theorem far_inner (a : ℝ) (v : Space) : ⟪far e A n a, v⟫_ℂ = ∫ t, ∑ B, A.G n t B * ⟪wake e (A.order n) (fun j => a * t j) B, v⟫_ℂ ∂A.μ n := by
  rw [← inner_conj_symm, far, ← integral_inner (integrable_finset_sum _ fun B _ => far_integrable e A hC a B), ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [inner_conj_symm, sum_inner]
  exact Finset.sum_congr rfl fun B _ => by rw [inner_smul_left, Complex.conj_conj]

theorem far_small (a : ℝ) : ‖far e A n a‖ ≤ (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * C := by
  refine (norm_integral_le_of_norm_le (g := fun t => ∑ B, ‖A.G n t B‖ * C) (integrable_finset_sum _ fun B _ => (A.int n B).norm.mul_const C) (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
    rw [norm_smul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left (hC _ B) (norm_nonneg _)
  · rw [integral_finset_sum _ fun B _ => (A.int n B).norm.mul_const _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun B _ => integral_mul_const _ _

/-- Limits under the integral. -/
theorem limit {v : ℝ → Space} {K : ℝ} (hv : ∀ a, ‖v a‖ ≤ K) {g : Row n → ℂ} (h : ∀ᵐ t ∂A.μ n, ∀ B, Tendsto (fun a : ℝ => ⟪wake e (A.order n) (fun j => a * t j) B, v a⟫_ℂ) atTop (𝓝 (g B))) :
    Tendsto (fun a => ⟪far e A n a, v a⟫_ℂ) atTop (𝓝 (∫ t, ∑ B, A.G n t B * g B ∂A.μ n)) := by
  simp only [far_inner e A hC]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ∑ B, ‖A.G n t B‖ * (C * K)) (Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => Eventually.of_forall fun t => ?_) (integrable_finset_sum _ fun B _ => (A.int n B).norm.mul_const _) ?_
  · exact Finset.aestronglyMeasurable_fun_sum _ fun B _ => (A.int n B).aestronglyMeasurable.mul ((wake_stretched e _ a B).inner continuous_const).aestronglyMeasurable
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul (hC _ B) (hv a) (norm_nonneg _) ((norm_nonneg _).trans (hC t B))
  · filter_upwards [h] with t ht
    exact tendsto_finset_sum _ fun B _ => (ht B).const_mul _

/-- **One part of a plan at large scales.** -/
theorem far_away (free : Loose (A.μ n)) : Tendsto (far e A n) atTop (𝓝 (conj (still A n) • into empty)) := by
  obtain ⟨inj, apart⟩ := free
  let K := (∑ B, ∫ t, ‖A.G n t B‖ ∂A.μ n) * C
  have o : ⟪into empty, into empty⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, into.norm_map, empty_length]
    norm_num
  -- with empty space
  have one : Tendsto (fun a => ⟪far e A n a, into empty⟫_ℂ) atTop (𝓝 (still A n)) := by
    refine limit e A hC (v := fun _ => into empty) (K := ‖into empty‖) (fun _ => le_rfl) (inj.mono fun t ht B => ?_)
    simp only [wake_empty]
    exact mean_far e _ (A.nodup n) t ht B
  -- with itself
  have two : Tendsto (fun a => ⟪far e A n a, far e A n a⟫_ℂ) atTop (𝓝 (still A n * conj (still A n))) := by
    have := limit e A hC (v := far e A n) (K := K) (far_small e A hC) (g := fun B => conj (still A n) * flat (A.order n) B) ?_
    · refine this.trans (le_of_eq (congrArg 𝓝 ?_))
      rw [still, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      beta_reduce
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun B _ => by ring
    · filter_upwards [inj, apart] with t ht hat B
      have sw := limit e A hC (v := fun a => wake e (A.order n) (fun j => a * t j) B) (K := C) (fun a => hC _ B) (g := fun B' => flat (A.order n) B' * flat (A.order n) B) (by
        filter_upwards [inj, hat] with t' ht' ne B'
        exact wake_far e _ _ (A.nodup n) (A.nodup n) t' t ht' ht (fun i j h => ne j i h.symm) B' B)
      have := (Complex.continuous_conj.tendsto _).comp sw
      refine (this.congr fun a => inner_conj_symm _ _).trans (le_of_eq (congrArg 𝓝 ?_))
      have e1 : (fun t' => ∑ B', A.G n t' B' * (flat (A.order n) B' * flat (A.order n) B)) = fun t' => (∑ B', A.G n t' B' * flat (A.order n) B') * flat (A.order n) B := funext fun t' => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun B' _ => by ring
      rw [e1, integral_mul_const, map_mul, flat_real]
      rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have three : Tendsto (fun a => ⟪far e A n a, far e A n a⟫_ℂ - conj (still A n) * ⟪far e A n a, into empty⟫_ℂ - still A n * conj ⟪far e A n a, into empty⟫_ℂ + still A n * conj (still A n)) atTop (𝓝 0) := by
    have := ((two.sub (one.const_mul (conj (still A n)))).sub (((Complex.continuous_conj.tendsto _).comp one).const_mul (still A n))).add_const (still A n * conj (still A n))
    refine this.trans (le_of_eq (congrArg 𝓝 ?_))
    ring
  have four := (Real.continuous_sqrt.tendsto _).comp three.norm
  rw [norm_zero, Real.sqrt_zero] at four
  refine four.congr fun a => ?_
  have sq : ⟪far e A n a - conj (still A n) • into empty, far e A n a - conj (still A n) • into empty⟫_ℂ = ⟪far e A n a, far e A n a⟫_ℂ - conj (still A n) * ⟪far e A n a, into empty⟫_ℂ - still A n * conj ⟪far e A n a, into empty⟫_ℂ + still A n * conj (still A n) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, o, Complex.conj_conj, inner_conj_symm]
    ring
  simp only [Function.comp_apply]
  rw [← sq, inner_self_eq_norm_sq_to_K, norm_pow]
  simp

end one

/-- **The stretched plan.** All instants are stretched by the factor `a`. The weights stay, and the mean values are the true ones for the new instants. -/
noncomputable def stretch {a : ℝ} (ha : 0 < a) (A : Plan p q) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, A.G n t = 0) : Plan (a * p) (a * q) :=
  finite (fun n => (A.μ n).map fun t j => a * t j) (fun n t => A.G n fun j => a⁻¹ * t j) A.order A.nodup
    (fun n B => ((Homeomorph.smulOfNeZero (α := Fin n → ℝ) a ha.ne').measurableEmbedding.integrable_map_iff).mpr ((A.int n B).congr (Eventually.of_forall fun t => by
      show A.G n t B = A.G n (fun j => a⁻¹ * (a * t j)) B
      simp only [inv_mul_cancel_left₀ ha.ne'])))
    (fun n t ⟨j, h1, h2⟩ => A.gap n _ ⟨j, by rw [lt_inv_mul_iff₀ ha]; exact h1, by rw [inv_mul_lt_iff₀ ha]; exact h2⟩) N fun n hn t => few n hn _

theorem pile_stretch (e : 1 / 2 < ε) {a : ℝ} (ha : 0 < a) (A : Plan p q) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, A.G n t = 0) (n : ℕ) : pile e (stretch ha A N few) n = far e A n a := by
  refine ((Homeomorph.smulOfNeZero (α := Fin n → ℝ) a ha.ne').measurableEmbedding.integral_map _).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show ∑ B, conj (A.G n (fun j => a⁻¹ * (a * t j)) B) • wake e (A.order n) (fun j => a * t j) B = _
  simp only [inv_mul_cancel_left₀ ha.ne']

/-- **At large scales empty space is sharp.** Take any finite recipe for the metric whose instants have a density, or at least no preferred values. Stretch its instants by the factor `a`, and keep the haze, which is wider than half a unit. The states that belong to the stretched recipe go over into empty space times a number for large `a`. The number is the value of the recipe in flat space. -/
theorem large (e : 1 / 2 < ε) (A : Plan p q) (N : ℕ) (few : ∀ n, N ≤ n → ∀ t, A.G n t = 0) (free : ∀ n, Loose (A.μ n)) :
    ∃ Ψ : ℝ → Space, (∀ (a : ℝ) (ha : 0 < a) (w : Word Place), ⟪Ψ a, into (state (word w))⟫_ℂ = value (stretch ha A N few) (shiftBy ε (plain w))) ∧
      Tendsto Ψ atTop (𝓝 (conj (∑ n ∈ Finset.range N, still A n) • into empty)) := by
  choose C hC using fun n => wake_bounded e (A.order n)
  refine ⟨fun a => ∑ n ∈ Finset.range N, far e A n a, fun a ha w => ?_, ?_⟩
  · rw [sum_inner, value, tsum_eq_sum (s := Finset.range N) fun n hn => ?_]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [← pile_stretch e ha A N few]
      exact pile_sees e (stretch ha A N few) (fun _ _ => rfl) (hC n) w
    · have z : ∀ t, (stretch ha A N few).G n t = 0 := fun t => few n (not_lt.mp fun h => hn (Finset.mem_range.mpr h)) _
      simp [part, z]
  · rw [map_sum, Finset.sum_smul]
    exact tendsto_finset_sum _ fun n _ => far_away e A (hC n) (free n)

#print axioms flat_real
#print axioms grows
#print axioms wakes_in
#print axioms mean_far
#print axioms wake_far
#print axioms wake_empty
#print axioms loose
#print axioms stretch_continuous
#print axioms wake_stretched
#print axioms far_integrable
#print axioms far_inner
#print axioms far_small
#print axioms limit
#print axioms far_away
#print axioms pile_stretch
#print axioms large
end Large
