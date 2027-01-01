import Soonafter
import Anystart

/- **A thin slab of sizes around the size at which the start is given.**

The state and its slope are given at the size `a₀`. `amount K a₀ R₀ Ψ Ψ₁` is what there is at this size, with fields below `R₀`: the square of the state, and the square of its slopes with the factor `K⁻²`, added up.

**What is proved.**
1. `slab`: let `e` be this amount. The sizes within `d` of `a₀`, with fields of at most `r = R₀ + (β - α) + 1`, hold at least `d e / L` of the state. With fields of at most `r₂` they hold at most `U d e`, and the whole range of sizes at most `U e`. If a bounded question `Z` sees nothing at the size `a₀`, then in the slab it sees at most `A ‖Z‖² d³ e`.
2. `hardly_slab`: so in the slab `Z` sees at most the part `A ‖Z‖² d²` of the state. The same slab of sizes stands on both sides. On the left the fields go up to `r₂`, on the right up to `r`.

The numbers `L`, `U`, `A` do not depend on `d`, on `K`, on the state or on `Z`.

**What this does not show.** `d` is chosen first, and then `K` has to be large enough. The start has to be bounded as in `Fieldwide.Bounded`. Every smooth start is (`Anystart.bounded_start`). Nothing is said about sizes far from `a₀`. -/
namespace Nearsize
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Goodwave Historywave Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldbalance
open Fieldenergy (join join_cont)

variable {n : ℕ}

/-! ### Boxes and balls -/

/-- A box, by the balls of fields at each size. -/
theorem box_up {a b ρ B : ℝ} (ab : a ≤ b) (ρ0 : 0 ≤ ρ) {g : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) (g0 : ∀ q, 0 ≤ g q) (h : ∀ c ∈ Icc a b, ∫ f in disc n (√n * ρ), g (join c f) ≤ B) : ∫ q in box a b ρ, g q ≤ (b - a) * B := by
  have e : ∫ q in box a b ρ, g q = ∫ c in Icc a b, ∫ f in Metric.closedBall 0 ρ, g (join c f) := Fieldflow.box_sum ρ0 cg
  rw [e]
  have i₁ : IntegrableOn (fun c => ∫ f in Metric.closedBall 0 ρ, g (join c f)) (Icc a b) := (slice_cont (isCompact_closedBall 0 ρ) cg).continuousOn.integrableOn_compact isCompact_Icc
  have i₂ : IntegrableOn (fun _ : ℝ => B) (Icc a b) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have le := setIntegral_mono_on i₁ i₂ measurableSet_Icc fun c hc => (Fieldwide.more_fields (disc_compact _) (box_disc ρ0) c g cg g0).trans (h c hc)
  rwa [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ab)] at le

/-- The balls of fields at each size, by the box. -/
theorem box_low {a b ρ : ℝ} (ab : a ≤ b) (ρ0 : 0 ≤ ρ) {g : (Fin (n + 1) → ℝ) → ℝ} (cg : Continuous g) (g0 : ∀ q, 0 ≤ g q) : ∫ c in a..b, ∫ f in disc n ρ, g (join c f) ≤ ∫ q in box a b ρ, g q := by
  have e : ∫ q in box a b ρ, g q = ∫ c in Icc a b, ∫ f in Metric.closedBall 0 ρ, g (join c f) := Fieldflow.box_sum ρ0 cg
  rw [e, intervalIntegral.integral_of_le ab, ← integral_Icc_eq_integral_Ioc]
  have i₁ : IntegrableOn (fun c => ∫ f in disc n ρ, g (join c f)) (Icc a b) := (slice_cont (disc_compact _) cg).continuousOn.integrableOn_compact isCompact_Icc
  have i₂ : IntegrableOn (fun c => ∫ f in Metric.closedBall 0 ρ, g (join c f)) (Icc a b) := (slice_cont (isCompact_closedBall 0 _) cg).continuousOn.integrableOn_compact isCompact_Icc
  exact integral_mono i₁ i₂ fun c => Fieldwide.more_fields (isCompact_closedBall 0 _) (disc_sub ρ0) c g cg g0

/-- A little room around a ball that contains a box. -/
theorem disc_room {ρ x : ℝ} (ρ0 : 0 ≤ ρ) (x0 : 0 ≤ x) : disc n (√n * ρ + x) ⊆ disc n (√n * (ρ + x)) := by
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · rw [Fieldwide.disc_none n0, Fieldwide.disc_none n0]
  · have n1 : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast n0)
    exact disc_mono (by positivity) (by nlinarith)

/-- **What is counted at the size `a₀`:** the state and its slopes, each with one factor `1 / K`, for fields below `R₀`. -/
noncomputable def amount {W : Type*} [NormedAddCommGroup W] (K a₀ R₀ : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : ℝ := ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f)

/-- The amount is not negative. -/
theorem amount_nonneg {W : Type*} [NormedAddCommGroup W] (K a₀ R₀ : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) : 0 ≤ amount K a₀ R₀ Ψ Ψ₁ := integral_nonneg fun f => by
  show 0 ≤ full K⁻¹ Ψ Ψ₁ (join a₀ f)
  unfold full
  positivity

/-- The amount is not zero if the start is not zero somewhere below `R₀`. -/
theorem amount_pos {W : Type*} [NormedAddCommGroup W] {K a₀ R₀ : ℝ} (K0 : 0 < K) {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (c : Continuous Ψ) (c₁ : ∀ i, Continuous (Ψ₁ i)) (some : ∃ f : Fin n → ℝ, ∑ x, f x ^ 2 < R₀ ^ 2 ∧ (Ψ (join a₀ f) ≠ 0 ∨ Ψ₁ 0 (join a₀ f) ≠ 0)) : 0 < amount K a₀ R₀ Ψ Ψ₁ := by
  have g0 : ∀ q, 0 ≤ full K⁻¹ Ψ Ψ₁ q := fun q => by unfold full; positivity
  have cg : Continuous fun f => full K⁻¹ Ψ Ψ₁ (join a₀ f) := (continuous_const.mul (continuous_finset_sum _ fun i _ => (c₁ i).norm.pow 2)).add (c.norm.pow 2) |>.comp (join_cont continuous_const continuous_id)
  obtain ⟨f, hf, ne⟩ := some
  rw [amount, setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun f => g0 _) (cg.continuousOn.integrableOn_compact (disc_compact _))]
  have o : IsOpen ({f : Fin n → ℝ | ∑ x, f x ^ 2 < R₀ ^ 2} ∩ {f | full K⁻¹ Ψ Ψ₁ (join a₀ f) ≠ 0}) := (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_ne_fun cg continuous_const)
  refine (o.measure_pos volume ⟨f, hf, ?_⟩).trans_le (measure_mono fun f hf => ⟨hf.2, le_of_lt (show ∑ x, f x ^ 2 < R₀ ^ 2 from hf.1)⟩)
  show K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 + ‖Ψ (join a₀ f)‖ ^ 2 ≠ 0
  have s0 : ‖Ψ₁ 0 (join a₀ f)‖ ^ 2 ≤ ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 := Finset.single_le_sum (f := fun i => ‖Ψ₁ i (join a₀ f)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  rcases ne with h | h
  · have := norm_pos_iff.mpr h
    have : 0 ≤ ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 := (sq_nonneg _).trans s0
    positivity
  · have h' := norm_pos_iff.mpr h
    have : 0 < ∑ i, ‖Ψ₁ i (join a₀ f)‖ ^ 2 := (by positivity : 0 < ‖Ψ₁ 0 (join a₀ f)‖ ^ 2).trans_le s0
    positivity

/-! ### The slab of sizes near the size `a₀` -/

section
variable {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-- **The slab of sizes within `d` of `a₀`.** Let `e` be the amount of the state at the size `a₀` below the field `R₀` (`amount`). For `K` large enough for `d`:
1. the slab contains at least `d e / L` of the state, with fields of at most `r`;
2. all sizes from `α` to `β` together contain at most `U e`, and the slab at most `U d e`, with fields of at most `r₂`;
3. what a question `Z` sees in the slab is at most `A ‖Z‖² d³ e`, if it sees nothing at the size `a₀`.
The numbers `L`, `U`, `A` do not depend on `d`, on `K`, on the state or on `Z`. -/
theorem slab [CompleteSpace W] (W' : Type*) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {α β v C a₀ R₀ R₁ r r₂ : ℝ} (P Θ : ℝ) (flat : Fieldflow.Tame α β v C V E) (h₀ : a₀ ∈ Ioo α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hr₂ : r ≤ r₂) (hR : R₀ + 2 * (β - α) + 3 + √n * (r₂ + 3) ≤ R₁) :
    ∃ L U A : ℝ, 0 < L ∧ 0 ≤ U ∧ 0 ≤ A ∧ ∀ d, 0 < d → d ≤ 1 → α ≤ a₀ - d → a₀ + d ≤ β → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      d * amount K a₀ R₀ Ψ Ψ₁ ≤ L * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 ∧
      ∫ q in box α β r₂, ‖Ψ q‖ ^ 2 ≤ U * amount K a₀ R₀ Ψ Ψ₁ ∧
      ∫ q in box (a₀ - d) (a₀ + d) r₂, ‖Ψ q‖ ^ 2 ≤ U * (d * amount K a₀ R₀ Ψ Ψ₁) ∧
      ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∫ q in box (a₀ - d) (a₀ + d) r₂, ‖Z (Ψ q)‖ ^ 2 ≤ A * ‖Z‖ ^ 2 * (d ^ 3 * amount K a₀ R₀ Ψ Ψ₁) := by
  have h₀' := Ioo_subset_Icc_self h₀
  have C0 := flat.grow h₀'
  have D0 : 0 < β - α := by linarith [h₀.1, h₀.2]
  have r20 : 0 ≤ r₂ := by rw [hr] at hr₂; linarith
  have rn : 0 ≤ √n * (r₂ + 3) := by positivity
  obtain ⟨L, U, L0, U0, thin⟩ := Soonafter.thin (P := P) (R₁ := R₁) flat h₀' R0 (abs_nonneg Θ) (by linarith : 0 ≤ r₂ + 3) (by linarith) (by linarith)
  obtain ⟨A, K₁, A0, K11, hardly⟩ := Soonafter.hardly (W' := W') flat C0 (by positivity : 0 ≤ √n * r₂)
  refine ⟨L + 1, (β - α + 2) * U, 2 * A * U, by positivity, by positivity, by positivity, fun d d0 d1 hα hβ => ?_⟩
  obtain ⟨K₀, K01, thin⟩ := thin (a₀ - d) (a₀ + d) hα (by linarith) hβ
  refine ⟨max K₀ K₁, K01.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ so st => ?_⟩
  obtain ⟨low, up⟩ := thin K ((le_max_left _ _).trans hK) Ψ Ψ₁ Ψ₂ so (st.more (le_abs_self Θ))
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  have cn : Continuous fun q => ‖Ψ q‖ ^ 2 := cΨ.norm.pow 2
  have e0 := amount_nonneg K a₀ R₀ Ψ Ψ₁
  obtain ⟨e, he⟩ : ∃ e, e = amount K a₀ R₀ Ψ Ψ₁ := ⟨_, rfl⟩
  have he' : ∫ f in disc n R₀, full K⁻¹ Ψ Ψ₁ (join a₀ f) = e := he.symm
  rw [he'] at low up
  rw [← he] at e0 ⊢
  have le1 : ∀ c, ∀ k : Set (Fin n → ℝ), IsCompact k → ∫ f in k, ‖Ψ (join c f)‖ ^ 2 ≤ ∫ f in k, full K⁻¹ Ψ Ψ₁ (join c f) := fun c k kc =>
    integral_mono (adds kc c (g := fun q => ‖Ψ q‖ ^ 2) cn) (adds kc c (g := full K⁻¹ Ψ Ψ₁) ((continuous_const.mul (continuous_finset_sum _ fun i _ => (cΨ₁ i).norm.pow 2)).add cn)) fun f => le_add_of_nonneg_left (by positivity)
  have big : ∀ c ∈ Icc α β, ∫ f in disc n (√n * r₂ + 3), ‖Ψ (join c f)‖ ^ 2 ≤ U * e := fun c hc =>
    (Fieldwide.more_fields (disc_compact _) (disc_room r20 (by norm_num)) c (fun q => ‖Ψ q‖ ^ 2) cn fun _ => sq_nonneg _).trans ((le1 c _ (disc_compact _)).trans (up c hc))
  have mid : ∀ c ∈ Icc α β, ∫ f in disc n (√n * r₂), ‖Ψ (join c f)‖ ^ 2 ≤ U * e := fun c hc =>
    (Fieldwide.more_fields (disc_compact _) (disc_mono (by positivity) (by linarith)) c (fun q => ‖Ψ q‖ ^ 2) cn fun _ => sq_nonneg _).trans (big c hc)
  have sub : ∀ c ∈ Icc (a₀ - d) (a₀ + d), c ∈ Icc α β := fun c hc => ⟨hα.trans hc.1, hc.2.trans hβ⟩
  have Ue := mul_nonneg U0 e0
  have len : a₀ + d - (a₀ - d) = 2 * d := by ring
  refine ⟨?_, ?_, ?_, fun Z zero => ?_⟩
  · have b := box_low (by linarith : a₀ - d ≤ a₀ + d) (by rw [hr]; linarith : 0 ≤ r) cn fun _ => sq_nonneg _
    rw [len, ← hr] at low
    have i0 : 0 ≤ ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have := low.trans (mul_le_mul_of_nonneg_left b L0)
    nlinarith [mul_nonneg d0.le e0]
  · have := box_up (by linarith : α ≤ β) r20 cn (fun _ => sq_nonneg _) mid
    linarith
  · have := box_up (by linarith : a₀ - d ≤ a₀ + d) r20 cn (fun _ => sq_nonneg _) fun c hc => mid c (sub c hc)
    rw [len] at this
    nlinarith [mul_nonneg D0.le (mul_nonneg d0.le Ue)]
  · have h := hardly K ((le_max_right _ _).trans hK) Ψ Ψ₁ Ψ₂ so a₀ d d0 d1 hα hβ Z zero (U * e) fun b hb => big b (sub b hb)
    have := box_up (by linarith : a₀ - d ≤ a₀ + d) r20 (g := fun q => ‖Z (Ψ q)‖ ^ 2) (by fun_prop) (fun _ => sq_nonneg _) h
    rw [len] at this
    refine this.trans (le_of_eq (by ring))

/-- **What is not in the content at one size is hardly in it in the slab around this size.** On both sides there is the same slab of sizes, within `d` of `a₀`. On the left the fields go up to `r₂`, and on the right up to `r = R₀ + (β - α) + 1`. The share is at most `A ‖Z‖² d²`, with a number `A` that does not depend on `d`, on `K`, on the state or on `Z`. -/
theorem hardly_slab [CompleteSpace W] (W' : Type*) [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {α β v C a₀ R₀ R₁ r r₂ : ℝ} (P Θ : ℝ) (flat : Fieldflow.Tame α β v C V E) (h₀ : a₀ ∈ Ioo α β) (R0 : 0 ≤ R₀) (hr : r = R₀ + (β - α) + 1) (hr₂ : r ≤ r₂) (hR : R₀ + 2 * (β - α) + 3 + √n * (r₂ + 3) ≤ R₁) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d, 0 < d → d ≤ 1 → α ≤ a₀ - d → a₀ + d ≤ β → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves univ K metric 0 0 0 0 V E Ψ Ψ₁ Ψ₂ → Fieldwide.Bounded K a₀ R₀ R₁ P Θ Ψ Ψ₁ Ψ₂ →
      ∀ Z : W →L[ℂ] W', (∀ f, Z (Ψ (join a₀ f)) = 0 ∧ Z (Ψ₁ 0 (join a₀ f)) = 0) → ∫ q in box (a₀ - d) (a₀ + d) r₂, ‖Z (Ψ q)‖ ^ 2 ≤ A * ‖Z‖ ^ 2 * d ^ 2 * ∫ q in box (a₀ - d) (a₀ + d) r, ‖Ψ q‖ ^ 2 := by
  obtain ⟨L, U, A, L0, -, A0, h⟩ := slab W' P Θ flat h₀ R0 hr hr₂ hR
  refine ⟨A * L, by positivity, fun d d0 d1 hα hβ => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h d d0 d1 hα hβ
  refine ⟨K₀, K1, fun K hK Ψ Ψ₁ Ψ₂ so st Z zero => ?_⟩
  obtain ⟨low, -, -, few⟩ := h K hK Ψ Ψ₁ Ψ₂ so st
  refine (few Z zero).trans ?_
  have := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ A * ‖Z‖ ^ 2 * d ^ 2)
  refine (le_of_eq (by ring)).trans (this.trans (le_of_eq (by ring)))
end

#print axioms box_up
#print axioms box_low
#print axioms disc_room
#print axioms amount_nonneg
#print axioms amount_pos
#print axioms slab
#print axioms hardly_slab
end Nearsize
