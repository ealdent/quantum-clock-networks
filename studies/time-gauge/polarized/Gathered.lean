import Crest
import Meek
import Upright
import Haze

/- **Many waves together.** Take waves that are all made by the entry `T^{11}`, at any points. What the metric does to them behind a smooth haze can be written down exactly. The entry `M^{11}` gives back the same waves with a number in front, and one more wave whose length is small if the haze is wide. The number is the square of a product with one factor for each wave. -/
namespace Gathered
open Swaps Mirror Weave Entries Relations Conjugate Shift Halfplane Glide Evolve Faithful Metric Crest Meek Nearby Upright Lone
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- The product with one factor for each wave. -/
noncomputable def gain (r : List Right) (y : ℂ) : ℂ := (r.map fun z => (y + z.1) / (y + z.1 - 1)).prod

/-- The same with the point on the other side. -/
noncomputable def loss (r : List Right) (y : ℂ) : ℂ := (r.map fun z => (y + z.1) / (y + z.1 + 1)).prod

theorem gain_cons (z : Right) (r : List Right) (y : ℂ) : gain (z :: r) y = (y + z.1) / (y + z.1 - 1) * gain r y := by rw [gain, List.map_cons, List.prod_cons, gain]

theorem loss_cons (z : Right) (r : List Right) (y : ℂ) : loss (z :: r) y = (y + z.1) / (y + z.1 + 1) * loss r y := by rw [loss, List.map_cons, List.prod_cons, loss]

theorem down (r : List Right) (y : Right) : remove false false y (crest r) = gain r y.1 • crest r := (crest_lower r y).1

theorem side (r : List Right) (y : Right) : remove false true y (crest r) = 0 := (crest_lower r y).2.1

theorem last (r : List Right) (y : Right) : remove true true y (crest r) = loss r y.1 • crest r := (crest_lower r y).2.2

theorem bar_bar' (z : Right) : z.bar.bar = z := Subtype.ext (Complex.conj_conj _)

theorem adjoint' (a b : Bool) (y : Right) (q r : Waves) : ⟪remove a b y q, r⟫_ℂ = ⟪q, create a b y.bar r⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_conj_symm q, adjoint, bar_bar']

/-- **The length of one more wave** of the kind `T^{a1}`. -/
theorem one_more (a : Bool) (r : List Right) (z : Right) : ⟪create a false z (crest r), create a false z (crest r)⟫_ℂ =
    ((2 * z.1.re : ℝ) / ((2 * z.1.re : ℝ) - 1) : ℂ) * ⟪remove a false z.bar (crest r), remove a false z.bar (crest r)⟫_ℂ + ((2 * z.1.re : ℝ) / ((2 * z.1.re : ℝ) ^ 2 - 1) : ℂ) * ⟪remove a true z.bar (crest r), remove a true z.bar (crest r)⟫_ℂ := by
  have z2 := z.2
  have s : z.bar.1 + z.1 = ((2 * z.1.re : ℝ) : ℂ) := by
    show conj z.1 + z.1 = _
    rw [add_comm, Complex.add_conj]
  have n1 : (((2 * z.1.re : ℝ) : ℂ)) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have n2 : (((2 * z.1.re : ℝ) : ℂ)) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have x := exchange a false a false z.bar z (crest r)
  have pull : ∀ b (q : Waves), ⟪crest r, create a b z q⟫_ℂ = ⟪remove a b z.bar (crest r), q⟫_ℂ := fun b q => by rw [adjoint', bar_bar']
  rw [adjoint]
  have e : remove a false z.bar (create a false z (crest r)) = ((((2 * z.1.re : ℝ) : ℂ)) ^ 2 - 1)⁻¹ • ((((2 * z.1.re : ℝ) : ℂ) * (((2 * z.1.re : ℝ) : ℂ) - 1)) • create a false z (remove a false z.bar (crest r)) + ((2 * z.1.re : ℝ) : ℂ) • create a false z (remove a false z.bar (crest r))
      + ((((2 * z.1.re : ℝ) : ℂ) - 1) • create a true z (remove a true z.bar (crest r)) + create a true z (remove a true z.bar (crest r)) + ((((2 * z.1.re : ℝ) : ℂ) - 1) • create a false z (remove a false z.bar (crest r)) + create a false z (remove a false z.bar (crest r))))) := by
    rw [s] at x
    simpa only [if_true, Fintype.sum_bool] using x
  rw [e]
  simp only [inner_smul_right, inner_add_right, pull]
  generalize ⟪remove a false z.bar (crest r), remove a false z.bar (crest r)⟫_ℂ = A
  generalize ⟪remove a true z.bar (crest r), remove a true z.bar (crest r)⟫_ℂ = B
  generalize ((2 * z.1.re : ℝ) : ℂ) = t at n1 n2 ⊢
  have f : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
  rw [f]
  field_simp
  ring

/-- The same for lengths. -/
theorem one_more_sq (a : Bool) (r : List Right) (z : Right) : ‖create a false z (crest r)‖ ^ 2 =
    2 * z.1.re / (2 * z.1.re - 1) * ‖remove a false z.bar (crest r)‖ ^ 2 + 2 * z.1.re / ((2 * z.1.re) ^ 2 - 1) * ‖remove a true z.bar (crest r)‖ ^ 2 := by
  have h := one_more a r z
  simp only [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast at h ⊢
  exact h

/-- **The length of one more wave `T^{11}`.** -/
theorem first_sq (r : List Right) (z : Right) : ‖create false false z (crest r)‖ ^ 2 = 2 * z.1.re / (2 * z.1.re - 1) * (‖gain r (conj z.1)‖ ^ 2 * ‖crest r‖ ^ 2) := by
  rw [one_more_sq, side, down, norm_smul, norm_zero, mul_pow]
  simp only [Right.bar]
  ring

/-- **All that the wave `T^{11}` adds** is a number times the waves, and a rest that is short if the point of the wave is far to the right. -/
theorem rest_sq (r : List Right) (z : Right) : ‖create false false z (crest r) - conj (gain r (conj z.1)) • crest r‖ ^ 2 = (2 * z.1.re - 1)⁻¹ * (‖gain r (conj z.1)‖ ^ 2 * ‖crest r‖ ^ 2) := by
  have z2 := z.2
  have i : ⟪create false false z (crest r), crest r⟫_ℂ = gain r (conj z.1) * ⟪crest r, crest r⟫_ℂ := by
    rw [adjoint, down, inner_smul_right]
    rfl
  have n := @norm_sub_sq ℂ Waves _ _ _ (create false false z (crest r)) (conj (gain r (conj z.1)) • crest r)
  rw [n, first_sq, inner_smul_right, i, norm_smul, RCLike.norm_conj, inner_self_eq_norm_sq_to_K, ← mul_assoc (conj (gain r (conj z.1))), ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, mul_pow]
  have : RCLike.re ((((‖gain r (conj z.1)‖ ^ 2 : ℝ) : ℂ)) * ((‖crest r‖ : ℂ)) ^ 2) = ‖gain r (conj z.1)‖ ^ 2 * ‖crest r‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have t : 2 * z.1.re - 1 ≠ 0 := by linarith
  erw [this]
  field_simp
  ring

/-- No wave state of this kind is zero. -/
theorem crest_ne (r : List Right) : 0 < ‖crest r‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  have := crest_empty r
  rw [h, inner_zero_left] at this
  exact zero_ne_one this

theorem gain_bar (r : List Right) (y : ℂ) : gain (r.map Right.bar) y = conj (gain r (conj y)) := by
  rw [gain, gain, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp_def, Right.bar, map_div₀, map_sub, map_add, map_one, Complex.conj_conj]

theorem gain_smooth {ε ρ : ℝ} (ρ0 : 0 < ρ) (r : List Right) (far : ∀ z ∈ r, 1 + ε + ρ ≤ z.1.re) : DifferentiableOn ℂ (gain r) {y | -ε ≤ y.re} ∧ ∀ y : ℂ, -ε ≤ y.re → ‖gain r y‖ ≤ (1 + ρ⁻¹) ^ r.length := by
  induction r with
  | nil =>
    have : gain [] = fun _ => 1 := funext fun y => by simp [gain]
    rw [this]
    exact ⟨differentiableOn_const _, fun y _ => by simp⟩
  | cons z r ih =>
    obtain ⟨i1, i2⟩ := ih fun w hw => far w (List.mem_cons_of_mem _ hw)
    have hz := far z List.mem_cons_self
    have re : ∀ y : ℂ, -ε ≤ y.re → ρ ≤ (y + z.1 - 1).re := fun y hy => by
      rw [Complex.sub_re, Complex.add_re, Complex.one_re]
      linarith
    have ne : ∀ y : ℂ, -ε ≤ y.re → y + z.1 - 1 ≠ 0 := fun y hy e => by
      have := re y hy
      rw [e, Complex.zero_re] at this
      linarith
    have e : gain (z :: r) = fun y => (y + z.1) / (y + z.1 - 1) * gain r y := funext fun y => gain_cons z r y
    rw [e]
    refine ⟨((differentiableOn_id.add_const _).div ((differentiableOn_id.add_const _).sub_const _) fun y hy => ne y hy).mul i1, fun y hy => ?_⟩
    have f : (y + z.1) / (y + z.1 - 1) = 1 + (y + z.1 - 1)⁻¹ := by
      have := ne y hy
      field_simp
      ring
    rw [norm_mul, f, List.length_cons, pow_succ, mul_comm]
    refine mul_le_mul (i2 y hy) ?_ (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_inv]
    linarith [inv_anti₀ ρ0 ((re y hy).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))]

/-- Combinations of fixed states with bounded numbers in front are bounded. -/
theorem tied_bounded {V : Set ℂ} {f : ℂ → Acts} (h : Tied V f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ V, ‖into (state (f ζ))‖ ≤ C := by
  induction h with
  | const s => exact ⟨‖into (state s)‖, norm_nonneg _, fun _ _ => le_rfl⟩
  | add _ _ hf hg =>
    obtain ⟨C, C0, hC⟩ := hf
    obtain ⟨D, D0, hD⟩ := hg
    refine ⟨C + D, by positivity, fun ζ h => ?_⟩
    rw [map_add]
    refine (congrArg norm (into.map_add _ _)).trans_le ?_
    exact (norm_add_le _ _).trans (add_le_add (hC ζ h) (hD ζ h))
  | smul hm _ hf =>
    obtain ⟨C, C0, hC⟩ := hf
    obtain ⟨-, D, hD⟩ := hm
    refine ⟨|D| * C, by positivity, fun ζ h => ?_⟩
    rw [map_smul]
    refine (congrArg norm (into.map_smul _ _)).trans_le ?_
    rw [norm_smul]
    exact mul_le_mul ((hD ζ h).trans (le_abs_self _)) (hC ζ h) (norm_nonneg _) (abs_nonneg _)
  | same _ e hf =>
    obtain ⟨C, C0, hC⟩ := hf
    exact ⟨C, C0, fun ζ h => by rw [← e ζ h]; exact hC ζ h⟩

/-- What is left when a letter is taken away stays bounded. -/
theorem taken_bounded (a b : Bool) (r : List Right) : ∃ C, 0 ≤ C ∧ ∀ y : Right, ‖remove a b y (crest r)‖ ≤ C := by
  obtain ⟨C, C0, hC⟩ := tied_bounded (V := {ζ | 1 / 2 ≤ ζ.re}) ((Tied.const (letters r)).wipe (y := fun ζ => ζ) differentiableOn_id (fun ζ h => h) a b)
  refine ⟨C, C0, fun y => ?_⟩
  have := hC y.1 y.2.le
  rw [← lower_state, letters_state] at this
  exact (into.norm_map _).symm.trans_le this

/-- One more wave has a bounded length, away from the edge. -/
theorem more_bounded (a : Bool) (r : List Right) {η : ℝ} (e0 : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ z : Right, 1 / 2 + η ≤ z.1.re → ‖create a false z (crest r)‖ ≤ C := by
  obtain ⟨A, A0, hA⟩ := taken_bounded a false r
  obtain ⟨B, B0, hB⟩ := taken_bounded a true r
  refine ⟨√((1 + (2 * η)⁻¹) * (A ^ 2 + B ^ 2)), Real.sqrt_nonneg _, fun z hz => Real.le_sqrt_of_sq_le ?_⟩
  have t : 2 * η ≤ 2 * z.1.re - 1 := by linarith
  have t0 : 0 < 2 * z.1.re - 1 := by linarith
  have i := inv_anti₀ (by positivity : 0 < 2 * η) t
  have c : 2 * z.1.re / (2 * z.1.re - 1) = 1 + (2 * z.1.re - 1)⁻¹ := by field_simp; ring
  have c' : 2 * z.1.re / ((2 * z.1.re) ^ 2 - 1) ≤ 2 * z.1.re / (2 * z.1.re - 1) := div_le_div_of_nonneg_left (by linarith) t0 (by nlinarith)
  rw [one_more_sq, mul_add]
  have a1 : ‖remove a false z.bar (crest r)‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA _) 2
  have b1 : ‖remove a true z.bar (crest r)‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
  have k : 0 < 1 + (2 * η)⁻¹ := by positivity
  exact add_le_add (mul_le_mul (by linarith) a1 (by positivity) k.le) (mul_le_mul (by linarith) b1 (by positivity) k.le)

/-- The waves with one more wave, as a vector that depends on its point. -/
noncomputable def sways (a : Bool) (r : List Right) (z : ℂ) : Space := if h : 1 / 2 < z.re then into (create a false ⟨z, h⟩ (crest r)) else 0

theorem sways_eq (a : Bool) (r : List Right) {z : ℂ} (h : 1 / 2 < z.re) : sways a r z = into (create a false ⟨z, h⟩ (crest r)) := dif_pos h

theorem sways_known (a : Bool) (r : List Right) (q : Waves) : DifferentiableOn ℂ (fun z => ⟪into q, sways a r z⟫_ℂ) {z | 1 / 2 < z.re} := by
  obtain ⟨s, hs⟩ := state_surjective (back q)
  have sm : DifferentiableOn ℂ (fun k => meet s (put ((place k, a), false) (letters r))) right := by
    clear hs
    induction s using every with
    | zero => simp only [map_zero, LinearMap.zero_apply]; exact differentiableOn_const _
    | add x y hx hy => simp only [map_add, LinearMap.add_apply]; exact hx.add hy
    | mul k x hx => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact hx.const_mul k
    | one u => exact Fine.meet u ((letters_fine r).put place_smooth a false)
  have h := sm.comp (s := {z : ℂ | 1 / 2 < z.re}) (f := fun z => z - 1 / 2) (differentiableOn_id.sub_const _) fun z hz => by
    show 0 < (z - 1 / 2).re
    have : 1 / 2 < z.re := hz
    rw [Complex.sub_re]
    norm_num
    exact this
  refine h.congr fun z hz => ?_
  have hz' : 1 / 2 < z.re := hz
  have p : 0 < (z - 1 / 2).re := by rw [Complex.sub_re]; norm_num; exact hz'
  have e : place (z - 1 / 2) = ⟨z, hz'⟩ := Subtype.ext (by rw [place_eq p]; ring)
  rw [sways_eq a r hz', into.inner_map_map, inner_eq, ← hs]
  show product (state s) (entry a false ⟨z, hz'⟩ (crest r)) = meet s (put ((place (z - 1 / 2), a), false) (letters r))
  rw [e, ← letters_state, entry_state, product_state]

theorem sways_continuous (a : Bool) (r : List Right) {c ε : ℝ} (e : 1 / 2 < c * ε) : Continuous fun x : ℝ => sways a r (-(c * (x + ε * Complex.I) * Complex.I)) := by
  have re : ∀ x : ℝ, (-(c * (x + ε * Complex.I) * Complex.I)).re = c * ε := fun x => by simp
  have h : (fun x : ℝ => sways a r (-(c * (x + ε * Complex.I) * Complex.I))) = fun x : ℝ => into (state (put ((⟨-(c * (x + ε * Complex.I) * Complex.I), by rw [re]; exact e⟩, a), false) (letters r))) := funext fun x => by
    rw [sways_eq a r (by rw [re]; exact e), ← entry_state, letters_state]
    rfl
  rw [h]
  exact state_continuous ((acts_still (letters r)).put (Continuous.subtype_mk (by fun_prop) _) a false)

theorem crest_in (r : List Right) (far : ∀ z ∈ r, 3 / 2 < z.1.re) : ∃ r₀ : List Right, r = r₀.map (shifted (ahead 1 zero_le_one)) := by
  induction r with
  | nil => exact ⟨[], rfl⟩
  | cons z r ih =>
    obtain ⟨r₀, h⟩ := ih fun w hw => far w (List.mem_cons_of_mem _ hw)
    have hz := far z List.mem_cons_self
    refine ⟨⟨z.1 - 1, by rw [Complex.sub_re, Complex.one_re]; linarith⟩ :: r₀, ?_⟩
    rw [List.map_cons, ← h]
    refine congrArg (· :: r) (Subtype.ext ?_)
    show z.1 = z.1 - 1 + ((1 : ℝ) : ℂ)
    push_cast
    ring

theorem half_one : 1 / 2 < (ahead 1 zero_le_one).1.re := by
  show 1 / 2 < ((1 : ℝ) : ℂ).re
  norm_num

theorem crest_damped (r : List Right) (far : ∀ z ∈ r, 3 / 2 < z.1.re) : crest r ∈ Deep (1 / 2) := by
  obtain ⟨r₀, rfl⟩ := crest_in r far
  exact crest_deep _ half_one r₀

/-- **The first row of the metric on these waves.** -/
theorem metric_row (a : Bool) (r : List Right) (far : ∀ z ∈ r, 3 / 2 < z.1.re) (w : ℝ) (u : Deep (1 / 2)) : metric w a false u ⟨crest r, crest_damped r far⟩ = gain r (w * Complex.I) * ⟪feel a false w u, crest r⟫_ℂ := by
  obtain ⟨r₀, h⟩ := crest_in r far
  have key : ∀ b, feel false b w ⟨crest r, crest_damped r far⟩ = slide (ahead 1 zero_le_one) (remove false b (spot w _ half_one) (crest r₀)) := fun b =>
    feel_eq false b w _ half_one ((crest_slide _ r₀).trans (congrArg crest h.symm))
  have one : feel false false w ⟨crest r, crest_damped r far⟩ = gain r (w * Complex.I) • crest r := by
    rw [key, down, map_smul, crest_slide, ← h]
    refine congrArg (· • crest r) ?_
    rw [h, gain, gain, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun z _ => ?_)
    simp only [spot, shifted, Function.comp_def]
    rw [show w * Complex.I + (ahead 1 zero_le_one).1 + z.1 = w * Complex.I + (z.1 + (ahead 1 zero_le_one).1) by ring]
  have two : feel false true w ⟨crest r, crest_damped r far⟩ = 0 := by rw [key, side, map_zero]
  rw [metric, Fintype.sum_bool, one, two, inner_zero_right, zero_add, inner_smul_right]

/-- What comes out of the waves when the entry `M^{a1}` acts on them behind the haze with the weight `f`. Time is counted in steps of the length `c`. -/
noncomputable def mist (a : Bool) (f : ℂ → ℂ) (c ε : ℝ) (r : List Right) : Space := ∫ x : ℝ, (f (x + ε * Complex.I) * gain r (c * (x + ε * Complex.I) * Complex.I)) • sways a r (-(c * (x + ε * Complex.I) * Complex.I))

theorem turn_re (c : ℝ) (ζ : ℂ) : (c * ζ * Complex.I).re = -(c * ζ.im) := by simp

theorem line_im (x y : ℝ) : ((x : ℂ) + y * Complex.I).im = y := by simp

section
variable {c ε ρ : ℝ} {f : ℂ → ℂ} {D : ℝ → ℝ} {r : List Right}

theorem mist_integrable (a : Bool) (e0 : 0 ≤ ε) (e : 1 / 2 < c * ε) (ρ0 : 0 < ρ) (far : ∀ z ∈ r, 1 + c * ε + ρ ≤ z.1.re) (smooth : DifferentiableOn ℂ f {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}) (Di : Integrable D) (low : ∀ x y : ℝ, 0 ≤ y → y ≤ ε → ‖f (x + y * Complex.I)‖ ≤ D x) :
    Integrable fun x : ℝ => (f (x + ε * Complex.I) * gain r (c * (x + ε * Complex.I) * Complex.I)) • sways a r (-(c * (x + ε * Complex.I) * Complex.I)) := by
  have re : ∀ x : ℝ, (-(c * (x + ε * Complex.I) * Complex.I)).re = c * ε := fun x => by rw [Complex.neg_re, turn_re, line_im, neg_neg]
  have re' : ∀ x : ℝ, -(c * ε) ≤ (c * (x + ε * Complex.I) * Complex.I).re := fun x => by rw [turn_re, line_im]
  obtain ⟨gs, gb⟩ := gain_smooth ρ0 r far
  have cf : Continuous fun x : ℝ => f (x + ε * Complex.I) := smooth.continuousOn.comp_continuous (by fun_prop) fun x => by simp [e0]
  have cg : Continuous fun x : ℝ => gain r (c * (x + ε * Complex.I) * Complex.I) := gs.continuousOn.comp_continuous (by fun_prop) re'
  obtain ⟨C, C0, hC⟩ := more_bounded a r (η := c * ε - 1 / 2) (by linarith)
  refine (Di.mul_const ((1 + ρ⁻¹) ^ r.length * C)).mono' ((cf.mul cg).smul (sways_continuous a r e)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_smul, norm_mul, mul_assoc]
  have h : 1 / 2 < (-(c * (x + ε * Complex.I) * Complex.I)).re := by rw [re]; exact e
  refine mul_le_mul (low x ε e0 le_rfl) (mul_le_mul (gb _ (re' x)) ?_ (norm_nonneg _) (by positivity)) (by positivity) ((norm_nonneg _).trans (low x ε e0 le_rfl))
  rw [sways_eq a r h, into.norm_map]
  exact hC _ (by show 1 / 2 + (c * ε - 1 / 2) ≤ (-(c * (x + ε * Complex.I) * Complex.I)).re; rw [re]; linarith)

/-- **The haze with the weight `f` gives this vector**, seen from every damped state. -/
theorem mist_sees (a : Bool) (c0 : 0 < c) (e0 : 0 ≤ ε) (e : 1 / 2 < c * ε) (ρ0 : 0 < ρ) (far : ∀ z ∈ r, 1 + c * ε + ρ ≤ z.1.re) (far' : ∀ z ∈ r, 3 / 2 < z.1.re) (smooth : DifferentiableOn ℂ f {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}) (Di : Integrable D) (Dz : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => D (s n)) atTop (𝓝 0))
    (low : ∀ x y : ℝ, 0 ≤ y → y ≤ ε → ‖f (x + y * Complex.I)‖ ≤ D x) (u : Deep (1 / 2)) : ⟪into u.1, mist a f c ε r⟫_ℂ = ∫ s : ℝ, f s * metric (c * s) a false u ⟨crest r, crest_damped r far'⟩ := by
  obtain ⟨u, m, hm, q, rfl⟩ := u
  obtain ⟨gs, gb⟩ := gain_smooth ρ0 r far
  let r' := r.map (shifted m.bar)
  let H : ℂ → ℂ := fun ζ => f ζ * (gain r (c * ζ * Complex.I) * ⟪into q, sways a r' (-(c * ζ * Complex.I) + conj m.1)⟫_ℂ)
  have re : ∀ ζ : ℂ, (-(c * ζ * Complex.I) + conj m.1).re = c * ζ.im + m.1.re := fun ζ => by rw [Complex.add_re, Complex.neg_re, turn_re, neg_neg, Complex.conj_re]
  have start : ∀ s : ℝ, H s = f s * metric (c * s) a false ⟨slide m q, ⟨m, hm, q, rfl⟩⟩ ⟨crest r, crest_damped r far'⟩ := fun s => by
    have h : 1 / 2 < (-(c * (s : ℂ) * Complex.I) + conj m.1).re := by rw [re, Complex.ofReal_im, mul_zero, zero_add]; exact hm
    rw [metric_row a r far', feel_eq a false (c * s) _ hm rfl, slide_inner, adjoint', crest_slide, Complex.ofReal_mul]
    show f s * (gain r (c * s * Complex.I) * ⟪into q, sways a r' (-(c * (s : ℂ) * Complex.I) + conj m.1)⟫_ℂ) = _
    rw [sways_eq a r' h, into.inner_map_map]
    refine congrArg (fun z => f s * (gain r (c * s * Complex.I) * ⟪q, create a false z (crest r')⟫_ℂ)) (Subtype.ext ?_)
    show -(c * (s : ℂ) * Complex.I) + conj m.1 = conj (((c * s : ℝ) : ℂ) * Complex.I + m.1)
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have finish : ∀ x : ℝ, H (x + ε * Complex.I) = ⟪into (slide m q), (f (x + ε * Complex.I) * gain r (c * (x + ε * Complex.I) * Complex.I)) • sways a r (-(c * (x + ε * Complex.I) * Complex.I))⟫_ℂ := fun x => by
    have h : 1 / 2 < (-(c * (x + ε * Complex.I) * Complex.I) + conj m.1).re := by rw [re, line_im]; linarith
    have h' : 1 / 2 < (-(c * (x + ε * Complex.I) * Complex.I)).re := by rw [Complex.neg_re, turn_re, line_im, neg_neg]; exact e
    show f (x + ε * Complex.I) * (gain r (c * (x + ε * Complex.I) * Complex.I) * ⟪into q, sways a r' (-(c * (x + ε * Complex.I) * Complex.I) + conj m.1)⟫_ℂ) = _
    rw [inner_smul_right, ← mul_assoc (f _), sways_eq a r' h, sways_eq a r h', into.inner_map_map, into.inner_map_map, slide_inner]
    have : slide m.bar (create a false ⟨_, h'⟩ (crest r)) = create a false ⟨_, h⟩ (crest r') := by
      refine (move_entry m.bar a false ⟨_, h'⟩ (crest r)).trans ?_
      exact congrArg (entry a false _) (crest_slide m.bar r)
    rw [this]
  obtain ⟨C, C0, hC⟩ := more_bounded a r' (η := m.1.re - 1 / 2) (by linarith)
  have strip : ∀ ζ ∈ {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}, m.1.re ≤ (-(c * ζ * Complex.I) + conj m.1).re := fun ζ hζ => by
    rw [re]
    linarith [mul_nonneg c0.le hζ.1]
  have left : ∀ ζ ∈ {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}, -(c * ε) ≤ (c * ζ * Complex.I).re := fun ζ hζ => by
    rw [turn_re]
    linarith [mul_le_mul_of_nonneg_left hζ.2 c0.le]
  have Hs : DifferentiableOn ℂ H {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ ε} := by
    refine smooth.mul (DifferentiableOn.mul ?_ ?_)
    · exact gs.comp (f := fun ζ : ℂ => c * ζ * Complex.I) (by fun_prop) left
    · exact (sways_known a r' q).comp (f := fun ζ : ℂ => -(c * ζ * Complex.I) + conj m.1) (by fun_prop) fun ζ hζ => hm.trans_le (strip ζ hζ)
  have Hl : ∀ x y : ℝ, 0 ≤ y → y ≤ ε → ‖H (x + y * Complex.I)‖ ≤ D x * ((1 + ρ⁻¹) ^ r.length * (‖q‖ * C)) := fun x y y0 y1 => by
    have mem : (x + y * Complex.I : ℂ) ∈ {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ ε} := by rw [mem_setOf_eq, line_im]; exact ⟨y0, y1⟩
    have h := hm.trans_le (strip _ mem)
    show ‖f (x + y * Complex.I) * (gain r (c * (x + y * Complex.I) * Complex.I) * ⟪into q, sways a r' (-(c * (x + y * Complex.I) * Complex.I) + conj m.1)⟫_ℂ)‖ ≤ _
    rw [norm_mul, norm_mul, sways_eq a r' h, into.inner_map_map]
    refine mul_le_mul (low x y y0 y1) (mul_le_mul (gb _ (left _ mem)) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC _ ?_) (norm_nonneg _))) (norm_nonneg _) (by positivity)) (by positivity) ((norm_nonneg _).trans (low x y y0 y1))
    show 1 / 2 + (m.1.re - 1 / 2) ≤ (-(c * (x + y * Complex.I) * Complex.I) + conj m.1).re
    linarith [strip _ mem]
  have l := (Haze.lift (Di.mul_const ((1 + ρ⁻¹) ^ r.length * (‖q‖ * C))) (fun s hs => by simpa using (Dz s hs).mul_const _) e0 Hs Hl).2.2
  rw [mist, ← integral_inner (mist_integrable a e0 e ρ0 far smooth Di low), ← integral_congr_ae (Eventually.of_forall start), l]
  exact (integral_congr_ae (Eventually.of_forall finish)).symm

/-- **Behind a wide haze the entry `M^{11}` is a number** on these waves, up to a rest that is as small as one over the root of the width. The number is the average of the square of the product. -/
theorem sharp (c0 : 0 < c) (e0 : 0 ≤ ε) (e : 1 / 2 < c * ε) (ρ0 : 0 < ρ) (far : ∀ z ∈ r, 1 + c * ε + ρ ≤ z.1.re) (smooth : DifferentiableOn ℂ f {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}) (Di : Integrable D) (Dz : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => D (s n)) atTop (𝓝 0))
    (low : ∀ x y : ℝ, 0 ≤ y → y ≤ ε → ‖f (x + y * Complex.I)‖ ≤ D x) :
    ‖mist false f c ε r - (∫ s : ℝ, f s * ((‖gain r (c * s * Complex.I)‖ ^ 2 : ℝ) : ℂ)) • into (crest r)‖ ≤ (∫ x, D x) * (((1 + ρ⁻¹) ^ r.length) ^ 2 * (√(2 * (c * ε) - 1))⁻¹ * ‖crest r‖) := by
  have far2 : ∀ z ∈ r.map Right.bar, 1 + c * ε + ρ ≤ z.1.re := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    show _ ≤ (conj w.1).re
    rw [Complex.conj_re]
    exact far w hw
  obtain ⟨gs, gb⟩ := gain_smooth ρ0 r far
  obtain ⟨gs', gb'⟩ := gain_smooth ρ0 _ far2
  rw [List.length_map] at gb'
  let G := (1 + ρ⁻¹) ^ r.length
  have G0 : 0 ≤ G := by positivity
  let H : ℂ → ℂ := fun ζ => f ζ * (gain r (c * ζ * Complex.I) * gain (r.map Right.bar) (-(c * ζ * Complex.I)))
  have left : ∀ ζ ∈ {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}, -(c * ε) ≤ (c * ζ * Complex.I).re := fun ζ hζ => by
    rw [turn_re]
    linarith [mul_le_mul_of_nonneg_left hζ.2 c0.le]
  have left' : ∀ ζ ∈ {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ ε}, -(c * ε) ≤ (-(c * ζ * Complex.I)).re := fun ζ hζ => by
    rw [Complex.neg_re, turn_re, neg_neg]
    linarith [mul_nonneg c0.le hζ.1]
  have start : ∀ s : ℝ, H s = f s * ((‖gain r (c * s * Complex.I)‖ ^ 2 : ℝ) : ℂ) := fun s => by
    show f s * (gain r (c * s * Complex.I) * gain (r.map Right.bar) (-(c * (s : ℂ) * Complex.I))) = _
    rw [gain_bar, show conj (-(c * (s : ℂ) * Complex.I)) = c * s * Complex.I by rw [map_neg, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have l := Haze.lift (H := H) (Di.mul_const (G * G)) (fun s hs => by simpa using (Dz s hs).mul_const _) e0 (by
    refine smooth.mul (DifferentiableOn.mul ?_ ?_)
    · exact gs.comp (f := fun ζ : ℂ => c * ζ * Complex.I) (by fun_prop) left
    · exact gs'.comp (f := fun ζ : ℂ => -(c * ζ * Complex.I)) (by fun_prop) left') fun x y y0 y1 => by
      have mem : (x + y * Complex.I : ℂ) ∈ {ζ : ℂ | 0 ≤ ζ.im ∧ ζ.im ≤ ε} := by rw [mem_setOf_eq, line_im]; exact ⟨y0, y1⟩
      show ‖f (x + y * Complex.I) * (gain r (c * (x + y * Complex.I) * Complex.I) * gain (r.map Right.bar) (-(c * (x + y * Complex.I) * Complex.I)))‖ ≤ _
      rw [norm_mul, norm_mul]
      exact mul_le_mul (low x y y0 y1) (mul_le_mul (gb _ (left _ mem)) (gb' _ (left' _ mem)) (norm_nonneg _) G0) (by positivity) ((norm_nonneg _).trans (low x y y0 y1))
  rw [← integral_congr_ae (Eventually.of_forall start), l.2.2, mist, ← integral_smul_const, ← integral_sub (mist_integrable false e0 e ρ0 far smooth Di low) (l.2.1.smul_const _), ← integral_mul_const]
  refine norm_integral_le_of_norm_le (g := fun x => D x * (G ^ 2 * (√(2 * (c * ε) - 1))⁻¹ * ‖crest r‖)) (Di.mul_const _) (Eventually.of_forall fun x => ?_)
  have rz : (-(c * (x + ε * Complex.I) * Complex.I)).re = c * ε := by rw [Complex.neg_re, turn_re, line_im, neg_neg]
  have h : 1 / 2 < (-(c * (x + ε * Complex.I) * Complex.I)).re := by rw [rz]; exact e
  have t := rest_sq r ⟨_, h⟩
  have k : ‖create false false ⟨_, h⟩ (crest r) - conj (gain r (conj (-(c * (x + ε * Complex.I) * Complex.I)))) • crest r‖ ≤ (√(2 * (c * ε) - 1))⁻¹ * (G * ‖crest r‖) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [t, mul_pow, inv_pow, Real.sq_sqrt (by linarith), mul_pow]
    show (2 * (-(c * (x + ε * Complex.I) * Complex.I)).re - 1)⁻¹ * _ ≤ _
    rw [rz]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (gb _ ?_) 2) (by positivity)) (inv_nonneg.mpr (by linarith))
    rw [Complex.conj_re, rz]
    linarith
  show ‖(f (x + ε * Complex.I) * gain r (c * (x + ε * Complex.I) * Complex.I)) • sways false r (-(c * (x + ε * Complex.I) * Complex.I)) - (f (x + ε * Complex.I) * (gain r (c * (x + ε * Complex.I) * Complex.I) * gain (r.map Right.bar) (-(c * (x + ε * Complex.I) * Complex.I)))) • into (crest r)‖ ≤ _
  rw [← mul_assoc (f _), mul_smul _ (gain (r.map Right.bar) _), ← smul_sub, norm_smul, norm_mul, gain_bar, sways_eq false r h, ← into.map_smul, ← into.map_sub, into.norm_map]
  have d0 := (norm_nonneg _).trans (low x ε e0 le_rfl)
  calc _ ≤ D x * G * ((√(2 * (c * ε) - 1))⁻¹ * (G * ‖crest r‖)) := mul_le_mul (mul_le_mul (low x ε e0 le_rfl) (gb _ (by rw [turn_re, line_im])) (norm_nonneg _) d0) k (norm_nonneg _) (mul_nonneg d0 G0)
    _ = _ := by ring
end

#print axioms gain_cons
#print axioms loss_cons
#print axioms down
#print axioms side
#print axioms last
#print axioms bar_bar'
#print axioms adjoint'
#print axioms one_more
#print axioms one_more_sq
#print axioms first_sq
#print axioms rest_sq
#print axioms crest_ne
#print axioms gain_bar
#print axioms gain_smooth
#print axioms tied_bounded
#print axioms taken_bounded
#print axioms more_bounded
#print axioms sways_eq
#print axioms sways_known
#print axioms sways_continuous
#print axioms crest_in
#print axioms half_one
#print axioms crest_damped
#print axioms metric_row
#print axioms turn_re
#print axioms line_im
#print axioms mist_integrable
#print axioms mist_sees
#print axioms sharp
end Gathered
