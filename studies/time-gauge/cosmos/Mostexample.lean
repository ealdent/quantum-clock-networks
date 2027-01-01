import Mostgravity
import Ownages

/- **States of gravity for which nearly all starts are good, and the good starts carry weight.**

`Mostgravity.gravity_follow` is about every state that obeys the equations of gravity at finitely many places and whose momenta near `k₀` are at most `P` in the mean. It leaves two questions open. Is there a state other than zero that meets this with a number `P` that does not depend on `K`? And is this state large enough, so that there are good starts with a weight? Here both are answered with yes, for places that do not act on one another.

**What is proved.**
1. `quick_slope`, `radial_slope`: a solution of the equation of one place that is at most `M` in a range has a slope of at most a number times `K M` there. The number does not depend on `K` or on the solution.
2. `bounded`: take a state of `Localgravity` with one wave and one direction at each place. On every closed and bounded set inside the range its size is between two positive numbers that do not depend on `K`. Its slopes with the factor `1 / K` are at most a number times its size, at every point.
3. `sites_follow`: for any finite set of places, any smooth lapse, any closed and bounded set `k₀` of positive metrics with an inner point, and any allowed error and share, there are a time `T > 0`, a number `v > 0`, and for each large `K` a state that obeys all equations, with this property. In every grid there are finitely many good starts with the weight `v` or more, and the starts that are not good have together at most the allowed share of this weight. Nothing is asked of the state. The curvature at a place may be any smooth function of the determinant that is at most `2 Λ`.
4. `example_follow`: the same without curvature, for bodies with the levels `l x a` and the share one hundredth. The energy of the content is then the sum of the lapse times the energy of the body at each place (`energy_is`).

All positive metrics are allowed in `k₀`. The wave stops nowhere, because `R ≤ 2 Λ` and the numbers `σ` of each place are not both zero.

**What this does not show.** The places do not act on one another, and the momentum rules are left out. There is one wave with one direction at each place, and not a sum of waves. The range of the wave is chosen after `k₀` and the lapse. The numbers `K₀`, `v`, `E` and `T` are not given, and `T` can be short. They depend on `k₀`, the lapse, the levels, the wave and the allowed errors. The weight is the one of `Mostgood.heft`. It depends on the variables that are used for the metric, and it is not a probability. -/
namespace Mostexample

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Placegravity Strongweak Movingwave Gravitytime Historywave Anylaw Anyhistory Anylapse Anyevolution Localgravity

/-- **A bounded quick wave has bounded momentum.** -/
theorem quick_slope {v g : ℝ → ℝ} {lo hi V G M K : ℝ} (hv : ∀ t ∈ Icc lo hi, |v t| ≤ V) (hg : ∀ t ∈ Icc lo hi, |g t| ≤ G) (K1 : 1 ≤ K) (long : 2 ≤ K * (hi - lo)) {w w₁ : ℝ → ℂ}
    (d : ∀ t, HasDerivAt w (w₁ t) t) (d₁ : ∀ t, HasDerivAt w₁ (-(((K ^ 2 * v t + 2 * K * g t : ℝ) : ℂ) * w t)) t) (hM : ∀ t ∈ Icc lo hi, ‖w t‖ ≤ M) {t : ℝ} (ht : t ∈ Icc lo hi) : ‖w₁ t‖ ≤ (2 + V + 2 * G) * K * M := by
  have K0 : 0 < K := by linarith
  have V0 : 0 ≤ V := (abs_nonneg _).trans (hv t ht)
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hg t ht)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
  have h0 : 0 < 1 / K := by positivity
  have hh : 2 * (1 / K) ≤ hi - lo := by rw [mul_one_div, div_le_iff₀ K0]; linarith
  obtain ⟨t', ht', e⟩ : ∃ t' ∈ Icc lo hi, |t' - t| = 1 / K := by
    rcases le_total (t + 1 / K) hi with h | h
    · exact ⟨t + 1 / K, ⟨by linarith [ht.1], h⟩, by rw [add_sub_cancel_left, abs_of_pos h0]⟩
    · exact ⟨t - 1 / K, ⟨by linarith, by linarith [ht.2]⟩, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos h0]⟩
  have sub : uIcc t t' ⊆ Icc lo hi := uIcc_subset_Icc ht ht'
  have near : ∀ y ∈ uIcc t t', |y - t| ≤ 1 / K := fun y hy => (abs_sub_left_of_mem_uIcc hy).trans_eq e
  have b₂ : ∀ y ∈ uIcc t t', ‖-(((K ^ 2 * v y + 2 * K * g y : ℝ) : ℂ) * w y)‖ ≤ (K ^ 2 * (V + 2 * G)) * M := fun y hy => by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (hM y (sub hy)) (norm_nonneg _) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg K), abs_of_pos (by positivity : 0 < 2 * K)]
    have a := mul_le_mul_of_nonneg_left (hv y (sub hy)) (sq_nonneg K)
    have b := mul_le_mul_of_nonneg_left (hg y (sub hy)) (by positivity : 0 ≤ 2 * K)
    have c : K * G ≤ K ^ 2 * G := mul_le_mul_of_nonneg_right (by nlinarith) G0
    linarith
  have b₁ : ∀ y ∈ uIcc t t', ‖w₁ y - w₁ t‖ ≤ K * (V + 2 * G) * M := fun y hy => by
    refine ((convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le (fun y _ => (d₁ y).hasDerivWithinAt) b₂ left_mem_uIcc hy).trans ?_
    rw [Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (near y hy) (by positivity)).trans_eq ?_
    field_simp
  have a := (convex_uIcc t t').norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun y => w y - (y - t : ℝ) • w₁ t) (f' := fun y => w₁ y - w₁ t) (fun y _ => by
    have := (d y).sub (((hasDerivAt_id y).sub_const t).smul_const (w₁ t))
    rw [one_smul] at this
    exact this.hasDerivWithinAt) b₁ left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, e] at a
  simp only [sub_self, zero_smul, sub_zero] at a
  have s : ‖(t' - t : ℝ) • w₁ t‖ ≤ ‖w t' - (t' - t : ℝ) • w₁ t - w t‖ + ‖w t'‖ + ‖w t‖ := by
    have : (t' - t : ℝ) • w₁ t = -(w t' - (t' - t : ℝ) • w₁ t - w t) + w t' - w t := by abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans_eq ?_) _)
    rw [norm_neg, ← this]
  rw [norm_smul, Real.norm_eq_abs, e] at s
  have m := hM t ht
  have m' := hM t' ht'
  have q : 1 / K * ‖w₁ t‖ ≤ K * (V + 2 * G) * M * (1 / K) + 2 * M := by linarith
  have q := mul_le_mul_of_nonneg_left q K0.le
  have e₁ : K * (1 / K * ‖w₁ t‖) = ‖w₁ t‖ := by field_simp
  have e₂ : K * (K * (V + 2 * G) * M * (1 / K) + 2 * M) = (2 + V + 2 * G) * K * M := by field_simp; ring
  rwa [e₁, e₂] at q

/-- The same for the equation of one place, with a number `c` in front of the wave. The bound does not depend on the wave. -/
theorem radial_slope {X : Type*} {S : X → Type*} {D : Course X} {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) (f : D.Free Λ C) (x : X) (a : S x) :
    ∃ K₀ E : ℝ, 0 ≤ K₀ ∧ 0 ≤ E ∧ ∀ K, 1 ≤ K → K₀ ≤ K → ∀ u u₁ u₂, Radial K Λ (C x) (D.σ x) a u u₁ u₂ → ∀ (c : ℂ) (M : ℝ), (∀ t ∈ Icc (D.lo x) (D.hi x), ‖c * u t‖ ≤ M) → ∀ t ∈ Icc (D.lo x) (D.hi x), ‖c * u₁ t‖ ≤ E * K * M := by
  have G := going o f x a
  obtain ⟨V, V0, hV⟩ := Localgravity.bounded (lo := D.lo x) (hi := D.hi x) (G.sv 0).continuous.continuousOn
  obtain ⟨H, H0, hH⟩ := Localgravity.bounded (lo := D.lo x) (hi := D.hi x) (G.sg 0).continuous.continuousOn
  have L := sub_pos.mpr G.less
  refine ⟨2 / (D.hi x - D.lo x), 2 + V + 2 * H + |((D.σ x).1 + 2 * (D.σ x).2) / 3|, by positivity, by positivity, fun K K1 hK u u₁ u₂ r c M hM t ht => ?_⟩
  have K0 : 0 < K := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = D.σ x := ⟨_, rfl⟩
  rw [← hσ] at r hV ⊢
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ((K * (σ.1 + 2 * σ.2) / 3 : ℝ) : ℂ) * Complex.I := ⟨_, rfl⟩
  have dp : ∀ t, HasDerivAt (drift K (-σ)) (z * drift K (-σ) t) t := fun t => (drift_moves K (-σ) t).congr_deriv (by rw [hz, Prod.fst_neg, Prod.snd_neg]; push_cast; ring)
  have unit : ∀ t, ‖drift K (-σ) t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have size : ∀ t (y : ℂ), ‖c * (drift K (-σ) t * y)‖ = ‖c * y‖ := fun t y => by rw [mul_left_comm, norm_mul, unit, one_mul]
  have d : ∀ t, HasDerivAt (fun t => c * (drift K (-σ) t * u t)) (c * (drift K (-σ) t * (z * u t + u₁ t))) t := fun t => (((dp t).mul (r.slope t)).const_mul c).congr_deriv (by ring)
  have d₁ : ∀ t, HasDerivAt (fun t => c * (drift K (-σ) t * (z * u t + u₁ t))) (-(((K ^ 2 * square Λ (C x) σ t + 2 * K * pace (C x) a t : ℝ) : ℂ) * (c * (drift K (-σ) t * u t)))) t := fun t => by
    refine (((dp t).mul (((r.slope t).const_mul z).add (r.slope₁ t))).const_mul c).congr_deriv ?_
    have e := r.equation t
    have i := Complex.I_sq
    rw [Pi.add_apply, hz, square, pace]
    push_cast at e ⊢
    linear_combination (-(2 / 3) * c * drift K (-σ) t) * e + (c * drift K (-σ) t * K ^ 2 * (σ.1 + 2 * σ.2) ^ 2 / 9 * u t) * i
  have b := quick_slope hV hH K1 (by rwa [div_le_iff₀ L] at hK) d d₁ (fun t ht => by rw [size]; exact hM t ht) ht
  rw [size] at b
  have e : c * u₁ t = c * (z * u t + u₁ t) - z * (c * u t) := by ring
  have nz : ‖z‖ = K * |(σ.1 + 2 * σ.2) / 3| := by
    rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_pos K0]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul z, nz]
  have := mul_le_mul_of_nonneg_left (hM t ht) (by positivity : 0 ≤ K * |(σ.1 + 2 * σ.2) / 3|)
  linarith
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Placegravity Strongweak Movingwave Gravitytime Historywave Anylaw Anyhistory Anylapse Anyevolution Localgravity

section
variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- The functions of one variable that are multiplied in `single`. -/
noncomputable def ones (K : ℝ) (D : Course X) (u : ∀ x, S x → ℝ → ℂ) (b : ∀ x, S x) (m : X × Fin 3) : ℝ → ℂ := three K (D.σ m.1) (u m.1 (b m.1)) m.2

/-- `single` as a function of the logarithms of the minors. -/
noncomputable def oflogs (K : ℝ) (D : Course X) (α : (∀ x, S x) → ℂ) (u : ∀ x, S x → ℝ → ℂ) : (X × Fin 3 → ℝ) → Content S := sums (ones K D u) fun b => α b • Localgravity.pure b

theorem single_oflogs (K : ℝ) (D : Course X) (α : (∀ x, S x) → ℂ) (u : ∀ x, S x → ℝ → ℂ) (q : X × Pair → ℝ) : single K D α u q = oflogs K D α u (logs q) := by
  rw [single, state_is, oflogs, sums, sums, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

theorem sums_le {J β : Type*} [Fintype J] [Fintype β] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (f : β → J → ℝ → ℂ) (w : β → W) (y : J → ℝ) {M : ℝ} (h : ∀ j, ‖prod (f j) y‖ ≤ M) : ‖sums f w y‖ ≤ M * ∑ j, ‖w j‖ := by
  rw [sums, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)

/-- If all states with the waves `u` are bounded in the range, each product of waves is. -/
theorem ones_le {K A : ℝ} {D : Course X} {u : ∀ x, S x → ℝ → ℂ} (h : ∀ α : (∀ x, S x) → ℂ, ∀ q ∈ D.range, ‖single K D α u q‖ ≤ A * ∑ b, ‖α b‖) (b : ∀ x, S x) {y : X × Fin 3 → ℝ} (hy : ∀ x, y (x, 2) ∈ Icc (D.lo x) (D.hi x)) : ‖prod (ones K D u b) y‖ ≤ A := by
  obtain ⟨q, hq, e⟩ := logs_onto y
  have := h (Pi.single b 1) q ⟨hq, fun x => by rw [e]; exact hy x⟩
  rw [single_oflogs, e, oflogs, sums, Finset.sum_eq_single b (fun b' _ n => by simp [n]) fun n => absurd (Finset.mem_univ b) n, Finset.sum_eq_single b (fun b' _ n => by simp [n]) fun n => absurd (Finset.mem_univ b) n] at this
  simpa [norm_smul, norm_pure] using this

omit [∀ x, DecidableEq (S x)] in
/-- The slope of one factor makes the product larger by at most a number times `K`. -/
theorem ones_slope {D : Course X} {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) (f : D.Free Λ C) :
    ∃ K₀ E : ℝ, 1 ≤ K₀ ∧ 0 ≤ E ∧ ∀ K, K₀ ≤ K → ∀ u u₁ u₂ : ∀ x, S x → ℝ → ℂ, (∀ x a, Radial K Λ (C x) (D.σ x) a (u x a) (u₁ x a) (u₂ x a)) → ∀ A, (∀ b, ∀ y : X × Fin 3 → ℝ, (∀ x, y (x, 2) ∈ Icc (D.lo x) (D.hi x)) → ‖prod (ones K D u b) y‖ ≤ A) →
      ∀ b, ∀ y : X × Fin 3 → ℝ, (∀ x, y (x, 2) ∈ Icc (D.lo x) (D.hi x)) → ∀ x k, ‖prod (update (ones K D u b) (x, k) (three₁ K (D.σ x) (u₁ x (b x)) k)) y‖ ≤ E * K * A := by
  choose k e k0 e0 h using fun j : Σ x, S x => radial_slope o f j.1 j.2
  have le : ∀ (g : (Σ x, S x) → ℝ), (∀ j, 0 ≤ g j) → ∀ j, g j ≤ ∑ j, g j := fun g g0 j => Finset.single_le_sum (fun i _ => g0 i) (Finset.mem_univ j)
  have sk := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => k0 j
  have se := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => e0 j
  have σ0 : ∀ x, 0 ≤ |(D.σ x).1| + |(D.σ x).2| := fun x => by positivity
  have sσ := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => σ0 x
  refine ⟨1 + ∑ j, k j, ∑ j, e j + ∑ x, (|(D.σ x).1| + |(D.σ x).2|), by linarith, by linarith, fun K hK u u₁ u₂ r A hA b y hy x l => ?_⟩
  have K1 : 1 ≤ K := by linarith
  have K0 : 0 < K := by linarith
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA b y hy)
  have σl : |(D.σ x).1| + |(D.σ x).2| ≤ ∑ x, (|(D.σ x).1| + |(D.σ x).2|) := Finset.single_le_sum (f := fun x => |(D.σ x).1| + |(D.σ x).2|) (fun i _ => σ0 i) (Finset.mem_univ x)
  have turned : ∀ s : ℝ, |s| ≤ ∑ j, e j + ∑ x, (|(D.σ x).1| + |(D.σ x).2|) → ‖((K * s : ℝ) : ℂ) * Complex.I * prod (ones K D u b) y‖ ≤ (∑ j, e j + ∑ x, (|(D.σ x).1| + |(D.σ x).2|)) * K * A := fun s hs => by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos K0, mul_comm K]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hs K0.le) (hA b y hy) (norm_nonneg _) (by positivity)
  have n1 := abs_nonneg (D.σ x).1
  have n2 := abs_nonneg (D.σ x).2
  rw [prod_split _ x, rest_update]
  fin_cases l
  · refine le_of_eq_of_le ?_ (turned (D.σ x).1 (by linarith))
    rw [prod_split _ x]
    simp [ones, Localgravity.three, three₁]
    ring
  · refine le_of_eq_of_le ?_ (turned (D.σ x).2 (by linarith))
    rw [prod_split _ x]
    simp [ones, Localgravity.three, three₁]
    ring
  · obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∏ x' ∈ Finset.univ.erase x, ∏ k, ones K D u b (x', k) (y (x', k)) := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = quick K (D.σ x).1 (y (x, 0)) * quick K (D.σ x).2 (y (x, 1)) * Q := ⟨_, rfl⟩
    have all : ∀ t ∈ Icc (D.lo x) (D.hi x), ‖c * u x (b x) t‖ ≤ A := fun t ht => by
      have := hA b (update y (x, 2) t) fun x' => by
        by_cases n : x' = x
        · subst n
          rwa [update_self]
        · rw [update_of_ne fun h => n (congrArg Prod.fst h)]
          exact hy x'
      rw [prod_split _ x] at this
      have same : ∏ x' ∈ Finset.univ.erase x, ∏ k, ones K D u b (x', k) (update y (x, 2) t (x', k)) = Q := by
        rw [hQ]
        refine Finset.prod_congr rfl fun x' hx' => Finset.prod_congr rfl fun k _ => ?_
        rw [update_of_ne fun h => (Finset.mem_erase.mp hx').1 (congrArg Prod.fst h)]
      rw [same] at this
      refine le_of_eq_of_le (congrArg _ ?_) this
      rw [hc]
      simp [ones, Localgravity.three]
      ring
    have := h ⟨x, b x⟩ K K1 (by linarith [le k k0 ⟨x, b x⟩]) _ _ _ (r x (b x)) c A all (y (x, 2)) (hy x)
    refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans ?_)
    · rw [← hQ, hc]
      simp [ones, Localgravity.three, three₁]
      ring
    · have := le e e0 ⟨x, b x⟩
      gcongr
      linarith

/-- **The momenta of the state are bounded by a number that does not depend on `K`.** Choose for each place the numbers `σ`, a direction, and a range in which the universe does not stop, and amplitudes `α` that are not all zero. Let `k` be a closed and bounded set inside the range. Then there are numbers `c > 0` and `E` such that for every large `K` there is a state that obeys the equations of all places, whose size on `k` is between `c` and `E`, and whose slopes with the factor `1 / K` are at most `E` times its size at every point of `k`. -/
theorem bounded {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) {D : Course X} (f : D.Free Λ C) {α : (∀ x, S x) → ℂ} {b : ∀ x, S x} (hα : α b ≠ 0) {k : Set (X × Pair → ℝ)} (kc : IsCompact k) (kD : k ⊆ D.inner) :
    ∃ K₀ c E : ℝ, 1 ≤ K₀ ∧ 0 < c ∧ 0 ≤ E ∧ ∀ K, K₀ ≤ K → ∃ (u : ∀ x, S x → ℝ → ℂ) (Ψ₁ : X × Pair → (X × Pair → ℝ) → Content S), (alone Λ C).Obeyed K (single K D α u) ∧ ContinuousOn (single K D α u) (U X) ∧ (∀ i, ContinuousOn (Ψ₁ i) (U X)) ∧ (∀ i, SlopeOn (U X) (along i) (single K D α u) (Ψ₁ i)) ∧
      ∀ q ∈ k, c ≤ ‖single K D α u q‖ ∧ ‖single K D α u q‖ ≤ E ∧ ∀ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ≤ E * ‖single K D α u q‖ := by
  have kU : k ⊆ U X := fun q hq => (kD hq).1
  obtain ⟨K₁, A, B, K1, A0, B0, fits⟩ := wave_fits o f
  obtain ⟨K₂, E, K2, E0, steep⟩ := ones_slope o f
  obtain ⟨m, m0, low⟩ : ∃ m : ℝ, 0 < m ∧ ∀ q ∈ k, m ≤ ‖carried Λ C D α q‖ := by
    rcases k.eq_empty_or_nonempty with rfl | ne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    · obtain ⟨z, hz, le⟩ := kc.exists_isMinOn ne ((carried_smooth o f α 0).continuousOn.mono kD).norm
      exact ⟨_, norm_pos_iff.mpr (carried_ne f hα (inner_range D (kD hz))), fun q hq => le hq⟩
  choose L hL using fun j : (X × Fin 3) × (X × Pair) => kc.exists_bound_of_continuousOn ((lean_smooth (m := 0) j.1 j.2).continuousOn.mono kU)
  obtain ⟨L', hL'⟩ : ∃ L', L' = ∑ j, |L j| := ⟨_, rfl⟩
  have L0 : 0 ≤ L' := hL' ▸ by positivity
  have Lle : ∀ q ∈ k, ∀ m i, ‖lean q m i‖ ≤ L' := fun q hq m i => (hL (m, i) q hq).trans ((le_abs_self _).trans (hL' ▸ Finset.single_le_sum (f := fun j => |L j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (m, i))))
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ b, ‖α b‖ := ⟨_, rfl⟩
  have a0 : 0 ≤ a := ha ▸ by positivity
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ _m : X × Fin 3, L' * (E * A * a) := ⟨_, rfl⟩
  have F0 : 0 ≤ F := hF ▸ by positivity
  refine ⟨max K₁ (max K₂ (2 * (B * a) / m)), m / 2, A * a + F / (m / 2), K1.trans (le_max_left _ _), by positivity, by positivity, fun K hK => ?_⟩
  have hK1 := (le_max_left _ _).trans hK
  have hK2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K0 : 0 < K := by linarith
  obtain ⟨u, u₁, u₂, r, h⟩ := fits K hK1
  have s : ∀ (b : ∀ x, S x) m, ContDiff ℝ 2 (ones K D u b m) := fun b m => (three_smooth (r m.1 (b m.1)) m.2).1
  have sΦ : ContDiff ℝ 2 (oflogs K D α u) := sums_smooth s _
  have e : single K D α u = fun q => oflogs K D α u (logs q) := funext fun q => single_oflogs K D α u q
  have so := (h α).1
  rw [e] at so
  refine ⟨u, along₁ (oflogs K D α u), ?_⟩
  rw [e]
  refine ⟨so, sΦ.continuous.comp_continuousOn logs_cont, along₁_cont sΦ, state_slope sΦ, fun q hq => ?_⟩
  have hr := inner_range D (kD hq)
  obtain ⟨near, top⟩ := (h α).2 q hr
  rw [single_oflogs, ← ha] at near top
  have bot : m / 2 ≤ ‖oflogs K D α u (logs q)‖ := by
    have t : B / K * a ≤ m / 2 := by
      rw [div_le_iff₀ m0] at hK3
      rw [div_mul_eq_mul_div, div_le_iff₀ K0]
      linarith
    have n := norm_sub_norm_le (Complex.exp (((K * phase Λ C D q : ℝ) : ℂ) * Complex.I) • carried Λ C D α q) (oflogs K D α u (logs q))
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_sub_rev] at n
    linarith [low q hq]
  have slopes : ∀ i, ‖along₁ (oflogs K D α u) i q‖ ≤ K * F := fun i => by
    rw [along₁, hF, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' _ => ?_)
    obtain ⟨x, l⟩ := m'
    have p : part (oflogs K D α u) (x, l) = sums (fun b => update (ones K D u b) (x, l) (three₁ K (D.σ x) (u₁ x (b x)) l)) fun b => α b • Localgravity.pure b :=
      part_sums (fun b m => (s b m).of_le one_le_two) _ fun b t => three_moves (r x (b x)) l t
    have n := sums_le (fun b => update (ones K D u b) (x, l) (three₁ K (D.σ x) (u₁ x (b x)) l)) (fun b => α b • (Localgravity.pure b : Content S)) (logs q)
      fun b => steep K hK2 u u₁ u₂ r A (fun b y hy => ones_le (fun α q hq => ((h α).2 q hq).2) b hy) b (logs q) hr.2 x l
    have w : ∑ b, ‖α b • (Localgravity.pure b : Content S)‖ = a := by
      rw [ha]
      exact Finset.sum_congr rfl fun b _ => by rw [norm_smul, norm_pure, mul_one]
    rw [w] at n
    rw [norm_smul, p]
    refine (mul_le_mul (Lle q hq _ _) n (norm_nonneg _) L0).trans_eq ?_
    ring
  refine ⟨bot, top.trans (le_add_of_nonneg_right (by positivity)), fun i => ?_⟩
  have first : ‖(K : ℂ)⁻¹ • along₁ (oflogs K D α u) i q‖ ≤ F := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos K0, inv_mul_le_iff₀ K0]
    exact slopes i
  have up : F ≤ F / (m / 2) * ‖oflogs K D α u (logs q)‖ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left bot (by positivity))
    field_simp
  rw [add_mul]
  have : 0 ≤ A * a * ‖oflogs K D α u (logs q)‖ := by positivity
  linarith
end
end

section
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Placegravity Strongweak Movingwave Gravitytime Historywave Anylaw Anyhistory Anylapse Anyevolution Localgravity Manystarts Manytones Mostof Moststates Mostgood Mostgravity

/-- If the slopes are bounded by the state at every point, they are bounded in the mean. -/
theorem in_mean {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {U k : Set (ι → ℝ)} (kc : IsCompact k) (kU : k ⊆ U) {K E : ℝ} {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} (c : ContinuousOn Ψ U) (c₁ : ∀ i, ContinuousOn (Ψ₁ i) U) (h : ∀ q ∈ k, ∀ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ≤ E * ‖Ψ q‖) :
    ∑ i, ∫ q in k, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ (√(Fintype.card ι) * E) ^ 2 * ∫ q in k, ‖Ψ q‖ ^ 2 := by
  have i₀ : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) k := ((c.mono kU).norm.pow 2).integrableOn_compact kc
  have one : ∀ i, ∫ q in k, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ E ^ 2 * ∫ q in k, ‖Ψ q‖ ^ 2 := fun i => by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((((c₁ i).mono kU).const_smul _).norm.pow 2 |>.integrableOn_compact kc) (i₀.const_mul _) kc.measurableSet fun q hq => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h q hq i) 2
  refine (Finset.sum_le_sum fun i _ => one i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- A set with an inner point contains a ball, with room for the steps of a fine grid around it. -/
theorem ball_inside {ι : Type*} [Fintype ι] {k₀ : Set (ι → ℝ)} (inner : (interior k₀).Nonempty) :
    ∃ Q : Set (ι → ℝ), IsCompact Q ∧ Q ⊆ k₀ ∧ 0 < volume.real Q ∧ ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ q ∈ Q, ∀ a, far (q - a) ≤ Fintype.card ι / K → a ∈ k₀ := by
  obtain ⟨z, hz⟩ := inner
  obtain ⟨r, r0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have h0 : 0 < r / 2 := half_pos r0
  refine ⟨Metric.closedBall z (r / 2), isCompact_closedBall _ _, (Metric.closedBall_subset_closedBall (by linarith)).trans hr, ?_, 1 + Fintype.card ι / (r / 2) ^ 2, le_add_of_nonneg_right (by positivity), fun K hK q hq a ha => hr ?_⟩
  · exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ h0).ne' (isCompact_closedBall _ _).measure_lt_top.ne
  · have K0 : 0 < K := by
      have : (0 : ℝ) ≤ Fintype.card ι / (r / 2) ^ 2 := by positivity
      linarith
    have small : far (q - a) ≤ (r / 2) ^ 2 := by
      refine ha.trans ?_
      rw [div_le_iff₀ K0, mul_comm, ← div_le_iff₀ (by positivity)]
      linarith
    have near : ‖q - a‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg h0.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun i => (q - a) i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans small) h0.le
    rw [Metric.mem_closedBall] at hq ⊢
    have := dist_triangle a q z
    rw [dist_comm a q, dist_eq_norm q a] at this
    linarith

section
variable {X : Type*} [Fintype X] [DecidableEq X] {S : X → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

omit [DecidableEq X] in
/-- A range of the determinants that contains a given closed and bounded set of metrics. -/
theorem range_around {B : Set (X × Pair → ℝ)} (cB : IsCompact B) (BU : B ⊆ U X) (σ : X → ℝ × ℝ) (s : X → ℝ) : ∃ D : Course X, D.σ = σ ∧ D.s = s ∧ (∀ x, D.lo x < D.hi x) ∧ B ⊆ D.inner := by
  choose r hr using fun x : X => cB.exists_bound_of_continuousOn ((logs_smooth (m := 0) (x, 2)).continuousOn.mono BU)
  refine ⟨⟨σ, s, fun x => -|r x| - 1, fun x => |r x| + 1⟩, rfl, rfl, fun x => ?_, fun q hq => ⟨BU hq, fun x => ?_⟩⟩
  · have := abs_nonneg (r x)
    show -|r x| - 1 < |r x| + 1
    linarith
  · have h := abs_le.mp ((hr x q hq).trans (le_abs_self _))
    exact ⟨by show -|r x| - 1 < _; linarith [h.1], by show _ < |r x| + 1; linarith [h.2]⟩

/-- **States for which nearly all starts are good, and the good starts carry weight.** The places do not act on each other. The curvature at a place is any smooth function of the determinant there that is at most `2 Λ`, and so are the energies of the body there, without a bound. `N` is any smooth lapse, and there is no shift. `k₀` is any closed and bounded set of positive metrics with an inner point. Choose for each place the two numbers `σ` of a wave, not both zero, and its direction `s`, and amplitudes `α` of the levels that are not all zero. Choose the allowed break `δ` of the rules and the allowed share `θ`. The allowed error `η` is chosen after the time `T`, as small as one likes.

There are a time `T > 0` and numbers `v > 0` and `E` such that for every large `K` there is a state that obeys the equations of all places, with a size between `v` and `E` on the set `B`, and the following is true for every grid. There are finitely many good starts whose weights add up to at least `v`. All finite sets of starts with metrics in `k₀` that are not good have together at most the share `θ` of this weight. -/
theorem sites_follow [Nonempty X] {Λ : ℝ} {C : ∀ x, Site (S x)} (o : ∀ x, (C x).Smooth) (flat : ∀ x t, (C x).R t ≤ 2 * Λ) {n : ℕ} (many : 3 * Fintype.card (X × Pair) ≤ 2 * n) {N : X → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) (U X))
    {σ : X → ℝ × ℝ} (σ0 : ∀ x, σ x ≠ 0) {s : X → ℝ} (way : ∀ x, s x = 1 ∨ s x = -1) {α : (∀ x, S x) → ℂ} {b : ∀ x, S x} (hα : α b ≠ 0)
    {k₀ : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (within : k₀ ⊆ U X) (inner : (interior k₀).Nonempty) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {δ θ : ℝ} (δ0 : 0 < δ) (θ0 : 0 < θ) :
    ∃ R B T v E, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ k₀ ⊆ B ∧ 0 < T ∧ 0 < v ∧ ∃ D : Course X, D.σ = σ ∧ D.s = s ∧ ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∃ u, ∃ Ψ : (X × Pair → ℝ) → Content S, Ψ = single K D α u ∧ (alone Λ C).Obeyed K Ψ ∧ (∀ q ∈ B, v ≤ ‖Ψ q‖ ∧ ‖Ψ q‖ ≤ E) ∧ ∀ a₀ b₀ : X × Pair → ℝ,
      ∃ G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ G, Good (alone Λ C) N (fun _ _ => 0) k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ v ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ¬Good (alone Λ C) N (fun _ _ => 0) k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) →
          ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ θ * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  obtain ⟨R, B, c₀, R0, cB, BU, room, c0, follow⟩ := gravity_follow many (alone_good Λ o n) sN (S := fun _ _ => 0) (fun _ => contDiffOn_const) hk₀ within even₀ wide
  obtain ⟨D, hσ, hs, less, BD⟩ := range_around cB BU σ s
  have f : D.Free Λ C := free_if flat (by rw [hs]; exact way) less (by rw [hσ]; exact σ0)
  obtain ⟨K₁, m, E, K1, m0, E0, state⟩ := bounded o f hα cB BD
  obtain ⟨Q, cQ, Qk, vQ, K₂, K2, step⟩ := ball_inside inner
  have kB : k₀ ⊆ B := (Metric.self_subset_cthickening k₀).trans room
  obtain ⟨g, hg⟩ : ∃ g, g = c₀ * (m ^ 2 * volume.real Q) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  obtain ⟨V, hV⟩ : ∃ V, V = E ^ 2 * volume.real B + 1 := ⟨_, rfl⟩
  have V0 : 0 < V := by
    have : 0 ≤ volume.real B := measureReal_nonneg
    rw [hV]; positivity
  obtain ⟨T, T0, q, p, M, c, A, follow⟩ := follow (√(Fintype.card (X × Pair)) * E) δ (θ * g / (1 + θ) / V) δ0 (by positivity)
  refine ⟨R, B, T, min m (g / (1 + θ)), E, R0, cB, BU, kB, T0, by positivity, D, hσ, hs, q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₃, K3, follow⟩ := follow η η0
  refine ⟨max K₁ (max K₂ K₃), K1.trans (le_max_left _ _), fun K hK => ?_⟩
  have hK1 := (le_max_left _ _).trans hK
  have hK2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  obtain ⟨u, Ψ₁, so, cΨ, cΨ₁, slope, size⟩ := state K hK1
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = single K D α u := ⟨_, rfl⟩
  rw [← hΨ] at so cΨ slope size
  refine ⟨u, Ψ, hΨ, so, fun q hq => ⟨(min_le_left _ _).trans (size q hq).1, (size q hq).2.1⟩, fun a₀ b₀ => ?_⟩
  obtain ⟨h₁, h₂⟩ := follow K hK3 Ψ Ψ₁ so cΨ₁ slope (in_mean hk₀.cthickening (room.trans BU) cΨ cΨ₁ fun q hq => (size q (room hq)).2.2) a₀ b₀
  obtain ⟨G, hG, sum⟩ := h₂ Q cQ (step K hK2)
  have above : ∫ q in B, ‖Ψ q‖ ^ 2 ≤ V := by
    have := setIntegral_mono_on (((cΨ.mono BU).norm.pow 2).integrableOn_compact cB) (integrableOn_const (μ := volume) (C := E ^ 2) cB.measure_lt_top.ne) cB.measurableSet fun q hq => pow_le_pow_left₀ (norm_nonneg _) (size q hq).2.1 2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at this
    linarith
  have below : m ^ 2 * volume.real Q ≤ ∫ q in Q, ‖Ψ q‖ ^ 2 := by
    have := setIntegral_mono_on (integrableOn_const (μ := volume) (C := m ^ 2) cQ.measure_lt_top.ne) (((cΨ.mono (Qk.trans within)).norm.pow 2).integrableOn_compact cQ) cQ.measurableSet fun q hq => pow_le_pow_left₀ m0.le (size q (kB (Qk hq))).1 2
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have lost : θ * g / (1 + θ) / V * ∫ q in B, ‖Ψ q‖ ^ 2 ≤ θ * (g / (1 + θ)) := by
    refine (mul_le_mul_of_nonneg_left above (by positivity)).trans_eq ?_
    field_simp
  have won : g / (1 + θ) ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
    have a := mul_le_mul_of_nonneg_left below c0.le
    rw [← hg] at a
    have e : g = g / (1 + θ) + θ * (g / (1 + θ)) := by field_simp
    linarith
  exact ⟨G, hG, (min_le_right _ _).trans won, fun F hF => (h₁ F hF).trans (lost.trans (mul_le_mul_of_nonneg_left won θ0.le))⟩

/-- **The example.** As in `sites_follow`, for places without curvature and with bodies whose levels are the constant numbers `l x a`, as in `Ownages`. The cosmological constant is not negative. For every finite set of places that is not empty, every smooth lapse `N` and every closed and bounded set `k₀` of positive metrics with an inner point there are `T > 0`, `v > 0` and `K₀`, and for every `K ≥ K₀` a state that obeys the equations of all places, such that for every grid: finitely many good starts have together at least the weight `v`, and all finite sets of starts with metrics in `k₀` that are not good have together at most one hundredth of the weight of these good starts. Along the history of a good start the content follows Schrödinger's equation with the energy `∑ N x * l x`, up to the relative error `η`. The state has the form `single`: one wave, with the chosen `σ`, direction and amplitudes. -/
theorem example_follow [Nonempty X] {Λ : ℝ} (Λ0 : 0 ≤ Λ) (l : ∀ x, S x → ℝ) {N : X → (X × Pair → ℝ) → ℝ} (sN : ∀ x, ∀ n : ℕ, ContDiffOn ℝ n (N x) (U X))
    {σ : X → ℝ × ℝ} (σ0 : ∀ x, σ x ≠ 0) {s : X → ℝ} (way : ∀ x, s x = 1 ∨ s x = -1) {α : (∀ x, S x) → ℂ} {b : ∀ x, S x} (hα : α b ≠ 0)
    {k₀ : Set (X × Pair → ℝ)} (hk₀ : IsCompact k₀) (within : k₀ ⊆ U X) (inner : (interior k₀).Nonempty) {M₀ : X × Pair → X × Pair → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : X × Pair → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    {δ : ℝ} (δ0 : 0 < δ) :
    ∃ R B T v E, 0 < R ∧ IsCompact B ∧ B ⊆ U X ∧ k₀ ⊆ B ∧ 0 < T ∧ 0 < v ∧ ∃ D : Course X, D.σ = σ ∧ D.s = s ∧ ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∃ u, ∃ Ψ : (X × Pair → ℝ) → Content S, Ψ = single K D α u ∧ (alone Λ fun x => Ownages.still (l x)).Obeyed K Ψ ∧ (∀ q ∈ B, v ≤ ‖Ψ q‖ ∧ ‖Ψ q‖ ≤ E) ∧ ∀ a₀ b₀ : X × Pair → ℝ,
      ∃ G : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ G, Good (alone Λ fun x => Ownages.still (l x)) N (fun _ _ => 0) k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) ∧ v ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((X × Pair → ℤ) × (X × Pair → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ k₀ ∧ ¬Good (alone Λ fun x => Ownages.still (l x)) N (fun _ _ => 0) k₀ B M₀ δ T R η q p M c A K Ψ (start K R a₀ b₀ x)) →
          ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ 1 / 100 * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) :=
  sites_follow (fun x => Ownages.still_smooth (l x)) (fun _ _ => by show (0 : ℝ) ≤ 2 * Λ; linarith) (n := 3 * Fintype.card (X × Pair)) (by omega) (fun x => sN x _) σ0 way hα hk₀ within inner even₀ wide δ0 (by norm_num)

/-- The energy in `Good` for this example is the lapse at each place times the energy of the body there. -/
theorem energy_is (Λ : ℝ) (l : ∀ x, S x → ℝ) (N : X → (X × Pair → ℝ) → ℝ) (q : X × Pair → ℝ) :
    ∑ x, N x q • (alone Λ fun x => Ownages.still (l x)).E x q + ∑ y : X × Fin 3, (0 : ℝ) • (alone Λ fun x => Ownages.still (l x)).P y q = ∑ x, N x q • Ownages.rest l x := by
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  rfl
end
end

#print axioms quick_slope
#print axioms radial_slope
#print axioms single_oflogs
#print axioms sums_le
#print axioms ones_le
#print axioms ones_slope
#print axioms bounded
#print axioms in_mean
#print axioms ball_inside
#print axioms range_around
#print axioms sites_follow
#print axioms example_follow
#print axioms energy_is
end Mostexample
