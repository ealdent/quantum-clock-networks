import Anytime
import Strongweak

/- **The packet exists, and the usual equation on an open set is enough.**

`Anytime.any_time` takes two things as given: a packet along the history (`Goes`), and a law that is smooth everywhere. Here both are removed.

**What is proved.** Along every history of a smooth law there is a packet, for every width that it can have at the start (`goes_exist`). Around every history in an open set `U` there is a tube in `U` (`room`). `usual_time` is the main theorem. The equation without time is given in its usual form on an open set `U`, with coefficients that are smooth on `U`, and with a self-adjoint energy of the content on `U`. The history stays in `U`. Then the packet exists, and what the state says about the content along the history follows Schrödinger's equation with the energy `h` that the content has on the history, up to the error of `any_time`. Nothing is assumed about the coefficients or about the state outside `U`.

There are two more forms of the error. The neighbours of the answer are at most a constant times the weight of the state near the history, so the error is at most `C / √K` times this weight (`any_time_short`, `usual_time_short`). If the neighbours and the weight are at most `b` and `m` times the answer at the start, the error is at most `C b / √K + C m / √K ^ (n + 1)` times this answer, and the direction of the answer follows Schrödinger's equation too (`any_time_part`, `usual_time_part`).

**What this does not show.** It is not shown that the usual equation has a solution, or that there is a history in `U` for a given time `T`. The constant `C` depends on the history, on the start width and on the radius `R` of the tube, and no value is given for it. It is not shown that `b` and `m` are small, or that they stay bounded when `K` grows. This is a property of the state. The energy of the content is a bounded operator, and the number of heavy variables is finite. -/
namespace Anygoes
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anywave Anypart Anyhistory Anyorders Anyevolution Anytime Strongweak

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Part A. The packet exists -/

section
variable [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- What changes continuously with the place and the momentum does so along a continuous path. -/
theorem pull {X : Type*} [TopologicalSpace X] {f : (ι → ℝ) × (ι → ℝ) → X} (cf : Continuous f) {Q P : ℝ → ι → ℝ} (cq : Continuous Q) (cp : Continuous P) : Continuous fun s => f (Q s, P s) := cf.comp (cq.prodMk cp)

/-- The slopes of the coefficients change continuously along a continuous path. -/
theorem slopes_path {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : ℝ → ι → ℝ} (cq : Continuous Q) (cp : Continuous P) :
    (Continuous fun s => ham L (P s) (Q s)) ∧ (∀ i, Continuous fun s => speed L (P s) (Q s) i) ∧ (∀ i j, Continuous fun s => shear L (P s) (Q s) i j) ∧ ∀ i j, Continuous fun s => bowl (ham L (P s)) (Q s) i j := by
  obtain ⟨s₁, s₂, -, s₄, s₅⟩ := slopes_cont o
  refine ⟨?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · have h := pull s₁ cq cp
    exact h
  · have h := pull (s₂ i) cq cp
    exact h
  · have h := pull (s₄ i j) cq cp
    exact h
  · have h := pull (s₅ i j) cq cp
    exact h

omit [DecidableEq ι] in
/-- The rate of the number in the packet changes continuously along a continuous path. -/
theorem rate_cont {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : ℝ → ι → ℝ} (cq : Continuous Q) (cp : Continuous P) {M : ℝ → ι → ι → ℂ} (cM : ∀ i j, Continuous fun s => M s i j) :
    Continuous fun s => -(1 / 2) * (starRingEnd ℂ) (trace L (Q s) (fun i => (P s i : ℂ)) fun i j => (starRingEnd ℂ) (M s i j)) := by
  have a : Continuous fun s => ∑ i, ∑ j, (L.metric (Q s) i j : ℂ) * (starRingEnd ℂ) (M s i j) := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (Complex.continuous_ofReal.comp ((o.metric i j).continuous.comp cq)).mul (Complex.continuous_conj.comp (cM i j))
  have b : Continuous fun s => ∑ i, (L.first (Q s) i : ℂ) * (P s i : ℂ) := continuous_finset_sum _ fun i _ => (Complex.continuous_ofReal.comp ((o.first i).continuous.comp cq)).mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp cp))
  have d : Continuous fun s => 2 * (L.fade (Q s) : ℂ) := continuous_const.mul (Complex.continuous_ofReal.comp (o.fade.continuous.comp cq))
  exact continuous_const.mul (Complex.continuous_conj.comp ((a.add b).add d))

/-- The phase of the packet exists along a continuous path. -/
theorem phase_exist {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : ℝ → ι → ℝ} (cq : Continuous Q) (cp : Continuous P) : ∃ A : ℝ → ℝ, A 0 = 0 ∧ ∀ s, HasDerivAt A (∑ i, P s i * speed L (P s) (Q s) i - 1 / 2 * ham L (P s) (Q s)) s := by
  obtain ⟨s₁, s₂, -⟩ := slopes_path o cq cp
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s => ∑ i, P s i * speed L (P s) (Q s) i - 1 / 2 * ham L (P s) (Q s) := ⟨_, rfl⟩
  have cf : Continuous f := by
    rw [hf]
    exact (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp cp).mul (s₂ i)).sub (continuous_const.mul s₁)
  refine ⟨fun s => ∫ u in (0 : ℝ)..s, f u, intervalIntegral.integral_same, fun s => ?_⟩
  have := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 s) cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  exact this.congr_deriv (congrFun hf s)

/-- The width of the packet exists along a continuous path. -/
theorem width_exist {L : Law ι W} {n : ℕ} (o : L.Smooth n) {Q P : ℝ → ι → ℝ} (cq : Continuous Q) (cp : Continuous P) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M : ℝ → ι → ι → ℂ, M 0 = M₀ ∧ (∀ s i j, M s i j = M s j i) ∧ (∀ s i j, HasDerivAt (fun s => M s i j) (widens L (P s) (Q s) (M s) i j) s) ∧ ∀ T, Held T M := by
  obtain ⟨-, -, s₄, s₅⟩ := slopes_path o cq cp
  exact Anywidths.any_widths (P := fun s => L.metric (Q s)) (U := fun s => shear L (P s) (Q s)) (S := fun s => bowl (ham L (P s)) (Q s)) (fun i j => (o.metric i j).continuous.comp cq) s₄ s₅
    (fun s i j => o.even (Q s) i j) (fun s i j => bowl_even _ (Q s) i j) even₀ wide

/-- **Along every history there is a packet**, for every symmetric width `M₀` with a positive imaginary part at the start. -/
theorem goes_exist {L : Law ι W} {n : ℕ} (o : L.Smooth n) {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i)
    (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) : ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Goes L T q₀ p M c A := by
  have path : ∀ {f : ℝ → ι → ℝ}, ContinuousOn f (Icc 0 T) → ∃ F : ℝ → ι → ℝ, Continuous F ∧ ∀ s ∈ Icc 0 T, F s = f s := fun {f} cf =>
    ⟨IccExtend T0 ((Icc 0 T).restrict f), (continuousOn_iff_continuous_restrict.mp cf).Icc_extend', fun s hs => by rw [IccExtend_of_mem T0 _ hs]; rfl⟩
  obtain ⟨Q, cq, atQ⟩ := path y.cont
  obtain ⟨P, cp, atP⟩ := path y.cont_p
  obtain ⟨M, M0, even, dM, held⟩ := width_exist o cq cp even₀ wide
  obtain ⟨c, c0, cn, dc⟩ := Widths.factor (rate_cont o cq cp fun i j => continuous_iff_continuousAt.mpr fun s => (dM s i j).continuousAt)
  obtain ⟨A, A0, dA⟩ := phase_exist o cq cp
  refine ⟨M, c, A, M0, c0, cn, A0, even, fun s hs i j => ?_, fun s hs => ?_, fun s hs => ?_, held T⟩
  · rw [← atQ s hs, ← atP s hs]
    exact dM s i j
  · rw [← atQ s hs, ← atP s hs]
    exact dc s
  · rw [← atQ s hs, ← atP s hs]
    exact dA s

/-! ### Part B. Other forms of the error -/

/-- **The error without the neighbours.** The error is at most `C / √K` times the weight of the state near the history. -/
theorem any_time_short [CompleteSpace W] {L : Law ι W} (o : L.Smooth 0) (self : ∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • L.energy (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * w := by
  obtain ⟨C, C0, main⟩ := any_time 0 o self T0 R0 y g
  choose D D0 hD using fun m : ℕ => beside_le (W := W) m R0 (q₀ := q₀) (p := p) (c := c) (A := A) g.held
  refine ⟨C * (D 0 + D 1 + D 2) + C, by have := D0 0; have := D0 1; have := D0 2; positivity, fun K K1 Ψ cΨ so w hw φ cφ dφ start t ht => ?_⟩
  have w0 : 0 ≤ w := (weight_nonneg K R q₀ M c Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  have d0 := D0 0
  have d1 := D0 1
  have d2 := D0 2
  refine (main K K1 Ψ cΨ so ((D 0 + D 1 + D 2) * w) (by positivity) (fun s hs l hl => ?_) w hw φ cφ dφ start t ht).trans_eq (by ring)
  have le : D l.length ≤ D 0 + D 1 + D 2 := by
    have : l.length = 0 ∨ l.length = 1 ∨ l.length = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> linarith
  exact (hD l.length K K1 Ψ cΨ s hs l rfl).trans (mul_le_mul le (hw s hs) (weight_nonneg K R q₀ M c Ψ s) (by positivity))

end

/-- Schrödinger's equation with a self-adjoint energy keeps the norm. -/
theorem keeps {T : ℝ} {H : ℝ → W →L[ℂ] W} (self : ∀ s ∈ Icc 0 T, ∀ x y, ⟪H s x, y⟫_ℂ = ⟪x, H s y⟫_ℂ) {φ : ℝ → W} (cφ : ContinuousOn φ (Icc 0 T)) (dφ : ∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • H s (φ s))) s) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖φ t‖ = ‖φ 0‖ := by
  have d : ∀ s ∈ interior (Icc 0 T), HasDerivWithinAt (fun s => ‖φ s‖ ^ 2) 0 (interior (Icc 0 T)) s := fun s hs => by
    rw [interior_Icc] at hs
    have := Anyinside.slope_square (dφ s hs)
    rw [steady (self s (Ioo_subset_Icc_self hs)), mul_zero] at this
    exact this.hasDerivWithinAt
  have c : ContinuousOn (fun s => ‖φ s‖ ^ 2) (Icc 0 T) := cφ.norm.pow 2
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have a := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) c d (fun _ _ => le_rfl) h0 ht ht.1
  have b := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) c d (fun _ _ => le_rfl) h0 ht ht.1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (le_antisymm a b)

/-- Two vectors that are close have directions that are close. -/
theorem directions (x y : W) (y0 : y ≠ 0) : ‖(‖x‖⁻¹ : ℂ) • x - (‖y‖⁻¹ : ℂ) • y‖ ≤ 2 * (‖x - y‖ / ‖y‖) := by
  have ny := norm_pos_iff.mpr y0
  have a : ‖(‖y‖⁻¹ : ℂ) • x - (‖y‖⁻¹ : ℂ) • y‖ = ‖x - y‖ / ‖y‖ := by
    rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    ring
  have b : ‖(‖x‖⁻¹ : ℂ) • x - (‖y‖⁻¹ : ℂ) • x‖ ≤ ‖x - y‖ / ‖y‖ := by
    by_cases x0 : x = 0
    · rw [x0, smul_zero, smul_zero, sub_zero, norm_zero]
      positivity
    have nx := norm_pos_iff.mpr x0
    have e : ‖((‖x‖⁻¹ : ℂ) - (‖y‖⁻¹ : ℂ))‖ = |‖x‖⁻¹ - ‖y‖⁻¹| := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have f : ‖x‖⁻¹ - ‖y‖⁻¹ = (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) := by field_simp
    have h : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := (abs_norm_sub_norm_le y x).trans_eq (norm_sub_rev y x)
    rw [← sub_smul, norm_smul, e, f, abs_div, abs_of_pos (mul_pos nx ny)]
    calc |‖y‖ - ‖x‖| / (‖x‖ * ‖y‖) * ‖x‖ = |‖y‖ - ‖x‖| / ‖y‖ := by field_simp
      _ ≤ _ := by gcongr
  calc _ ≤ ‖(‖x‖⁻¹ : ℂ) • x - (‖y‖⁻¹ : ℂ) • x‖ + ‖(‖y‖⁻¹ : ℂ) • x - (‖y‖⁻¹ : ℂ) • y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [a]; linarith

/-- The answer `x` and the solution `φ` of Schrödinger's equation stay close, measured by the size of the answer at the start: as they are, divided by the size of the answer at the start, and each divided by its own size. The solution keeps its size. -/
def Follows (T ε : ℝ) (x φ : ℝ → W) : Prop :=
  ∀ t ∈ Icc 0 T, ‖x t - φ t‖ ≤ ε * ‖x 0‖ ∧ ‖φ t‖ = ‖x 0‖ ∧ ‖(‖x 0‖⁻¹ : ℂ) • x t - (‖x 0‖⁻¹ : ℂ) • φ t‖ ≤ ε ∧ ‖(‖x t‖⁻¹ : ℂ) • x t - (‖φ t‖⁻¹ : ℂ) • φ t‖ ≤ 2 * ε

/-- From the error to the error of the direction. -/
theorem follows {T ε : ℝ} {H : ℝ → W →L[ℂ] W} (self : ∀ s ∈ Icc 0 T, ∀ x y, ⟪H s x, y⟫_ℂ = ⟪x, H s y⟫_ℂ) {x φ : ℝ → W} (cφ : ContinuousOn φ (Icc 0 T)) (dφ : ∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • H s (φ s))) s) (start : φ 0 = x 0) (some : x 0 ≠ 0)
    (near : ∀ t ∈ Icc 0 T, ‖x t - φ t‖ ≤ ε * ‖x 0‖) : Follows T ε x φ := fun t ht => by
  have n0 := norm_pos_iff.mpr some
  have k : ‖φ t‖ = ‖x 0‖ := (keeps self cφ dφ ht).trans (by rw [start])
  have q : ‖x t - φ t‖ / ‖x 0‖ ≤ ε := (div_le_iff₀ n0).mpr (near t ht)
  refine ⟨near t ht, k, ?_, ?_⟩
  · rw [← smul_sub, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_eq_div]
    exact q
  · have := directions (x t) (φ t) (norm_pos_iff.mp (k ▸ n0))
    rw [k] at this ⊢
    linarith

section
variable [DecidableEq ι]

/-- **The error measured by the answer.** If the neighbours are at most `b` times the answer at the start, and the weight of the state near the history at most `m` times this answer, then the error is at most `C b / √K + C m / √K ^ (n + 1)` times this answer. The solution of Schrödinger's equation keeps its size, so the direction of the answer follows this equation too (`Follows`). -/
theorem any_time_part [CompleteSpace W] (n : ℕ) {L : Law ι W} (o : L.Smooth n) (self : ∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ → told K R q₀ p M c A Ψ 0 ≠ 0 →
      ∀ b, 0 ≤ b → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ b * ‖told K R q₀ p M c A Ψ 0‖) → ∀ m, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ m * ‖told K R q₀ p M c A Ψ 0‖) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • L.energy (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 →
        Follows T (C * b / √K + C * m / √K ^ (n + 1)) (told K R q₀ p M c A Ψ) φ := by
  obtain ⟨C, C0, main⟩ := any_time n o self T0 R0 y g
  refine ⟨C, C0, fun K K1 Ψ cΨ so some b b0 hb m hm φ cφ dφ start => follows (H := fun s => L.energy (q₀ s)) (fun s _ => self _) cφ dφ start some fun t ht => ?_⟩
  exact (main K K1 Ψ cΨ so _ (by positivity) hb _ hm φ cφ dφ start t ht).trans_eq (by ring)

/-! ### Part C. Only the neighbourhood of the history counts -/

omit [DecidableEq ι] in
/-- **Around a history in an open set there is a tube in this set.** -/
theorem room {U : Set (ι → ℝ)} (Uo : IsOpen U) {T : ℝ} {q₀ : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U) : ∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ U := by
  obtain ⟨δ, δ0, h⟩ := (isCompact_Icc.image_of_continuousOn cq).exists_cthickening_subset_open Uo (image_subset_iff.mpr inside)
  refine ⟨δ, δ0, fun R R0 le => ?_⟩
  rintro _ ⟨⟨s, x⟩, ⟨hs, hx⟩, rfl⟩
  refine h (Metric.mem_cthickening_of_dist_le _ (q₀ s) δ _ (mem_image_of_mem q₀ hs) ?_)
  rw [mem_closedBall_zero_iff, abs_of_pos R0] at hx
  simpa [dist_eq_norm] using hx.trans le

omit [Fintype ι] [DecidableEq ι] in
/-- The history itself is in the tube. -/
theorem path_in [Fintype ι] {T R : ℝ} {q₀ : ℝ → ι → ℝ} {s : ℝ} (hs : s ∈ Icc 0 T) : q₀ s ∈ tube T R q₀ := ⟨(s, 0), ⟨hs, by simp⟩, by simp⟩

/-- Two laws are the same near the point `q`, in all that the histories and the packets use. -/
def Alike (L L' : Law ι W) (q : ι → ℝ) : Prop := ∀ᶠ u in 𝓝 q, L.metric u = L'.metric u ∧ L.shift u = L'.shift u ∧ L.V u = L'.V u ∧ L.first u = L'.first u ∧ L.fade u = L'.fade u

/-- Laws that are the same near a point have the same slopes there. -/
theorem alike_slopes {L L' : Law ι W} {q : ι → ℝ} (e : Alike L L' q) (p : ι → ℝ) :
    ham L p q = ham L' p q ∧ speed L p q = speed L' p q ∧ hill (ham L p) q = hill (ham L' p) q ∧ shear L p q = shear L' p q ∧ bowl (ham L p) q = bowl (ham L' p) q := by
  have h : ham L p =ᶠ[𝓝 q] ham L' p := e.mono fun u ⟨a, b, c, _⟩ => by simp only [ham, a, b, c]
  have s : ∀ i, (fun u => speed L p u i) =ᶠ[𝓝 q] fun u => speed L' p u i := fun i => e.mono fun u ⟨a, b, _⟩ => by simp only [speed, a, b]
  refine ⟨h.eq_of_nhds, funext fun i => (s i).eq_of_nhds, funext fun i => ?_, funext fun i => funext fun k => ?_, funext fun i => funext fun j => ?_⟩
  · rw [hill, hill, h.fderiv_eq]
  · rw [shear, shear, hill, hill, (s i).fderiv_eq]
  · rw [bowl, bowl, h.fderiv.fderiv_eq]

/-- A history of one law is a history of every law that is the same near the history. -/
theorem motion_same {L L' : Law ι W} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (e : ∀ s ∈ Icc 0 T, Alike L L' (q₀ s)) (y : Motion L T q₀ p) : Motion L' T q₀ p where
  goes s hs i := by
    have := y.goes s hs i
    rwa [(alike_slopes (e s hs) (p s)).2.1] at this
  pushed s hs i := by
    have := y.pushed s hs i
    rwa [(alike_slopes (e s hs) (p s)).2.2.1] at this

/-- A packet of one law is a packet of every law that is the same near the history. -/
theorem goes_same {L L' : Law ι W} {T : ℝ} {q₀ p : ℝ → ι → ℝ} (e : ∀ s ∈ Icc 0 T, Alike L L' (q₀ s)) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) : Goes L' T q₀ p M c A where
  even := g.even
  width s hs i j := by
    obtain ⟨-, -, -, h, b⟩ := alike_slopes (e s hs) (p s)
    have := g.width s hs i j
    rwa [widens, h, b, (e s hs).self_of_nhds.1] at this
  number s hs := by
    obtain ⟨a, -, -, f, d⟩ := (e s hs).self_of_nhds
    have := g.number s hs
    rwa [trace, a, f, d] at this
  phase s hs := by
    obtain ⟨h, v, -⟩ := alike_slopes (e s hs) (p s)
    have := g.phase s hs
    rwa [h, v] at this
  held := g.held

omit [DecidableEq ι] in
/-- The answer, its neighbours and the weight depend only on the state in the tube. -/
theorem seen_same {T R : ℝ} (R0 : 0 < R) (K : ℝ) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} {Ψ Ψ' : (ι → ℝ) → W} (e : ∀ q ∈ tube T R q₀, Ψ' q = Ψ q) {s : ℝ} (hs : s ∈ Icc 0 T) :
    told K R q₀ p M c A Ψ' s = told K R q₀ p M c A Ψ s ∧ (∀ l, beside K R q₀ p M c A Ψ' s l = beside K R q₀ p M c A Ψ s l) ∧ weight K R q₀ M c Ψ' s = weight K R q₀ M c Ψ s := by
  have t : ∀ l, beside K R q₀ p M c A Ψ' s l = beside K R q₀ p M c A Ψ s l := fun l => by
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    beta_reduce
    rcases le_or_gt (far (q - q₀ s)) (R ^ 2) with h | h
    · rw [e q (in_tube hs h)]
    · rw [packet_out R0 K q₀ p M c A s h, mul_zero, zero_smul, zero_smul]
  refine ⟨by rw [← beside_nil, ← beside_nil, t], t, ?_⟩
  have cf : Continuous fun q : ι → ℝ => far (q - q₀ s) := by unfold far; fun_prop
  refine setIntegral_congr_fun (isClosed_le cf continuous_const).measurableSet fun q hq => ?_
  beta_reduce
  rw [e q (in_tube hs hq)]

/-! ### Part D. The usual equation on an open set -/

/-- A smooth law everywhere that does the same as the usual equation on `U`, as far as the history and the tube around it are concerned. -/
theorem stand_in [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U n G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T R : ℝ} {q₀ : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) (inside : tube T R q₀ ⊆ U) :
    ∃ L : Law ι W, L.Smooth n ∧ (∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) ∧ (∀ s ∈ Icc 0 T, Alike (weak G b a r d V h) L (q₀ s)) ∧ (∀ s ∈ Icc 0 T, L.energy (q₀ s) = h (q₀ s))
      ∧ ∀ K Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ → ∃ Ψ' : (ι → ℝ) → W, Continuous Ψ' ∧ (∀ q ∈ tube T R q₀, Ψ' q = Ψ q) ∧ Obeys L K (tube T R q₀) Ψ' := by
  obtain ⟨k, kc, tk, kU⟩ := exists_compact_between (Historywave.tube (R := R) cq) Uo inside
  obtain ⟨L, o, same, self', state⟩ := strong_whole Uo kc kU fine
  refine ⟨L, o, self' self, fun s hs => ?_, fun s hs => (same _ (interior_subset (tk (path_in hs)))).2.2.2.2.2.2, fun K Ψ Ψ₁ Ψ₂ so => ?_⟩
  · refine Filter.eventually_of_mem (isOpen_interior.mem_nhds (tk (path_in hs))) fun u hu => ?_
    obtain ⟨e₁, e₂, e₃, e₄, e₅, -⟩ := same u (interior_subset hu)
    exact ⟨e₁.symm, e₂.symm, e₃.symm, e₄.symm, e₅.symm⟩
  · obtain ⟨Ψ', cΨ', e, ob⟩ := state K Ψ Ψ₁ Ψ₂ so
    have sub : tube T R q₀ ⊆ k := fun q hq => interior_subset (tk hq)
    exact ⟨Ψ', cΨ', fun q hq => e q (sub hq), fun f f₁ f₂ t => ob f f₁ f₂
      ⟨t.cont, t.cont₁, t.cont₂, fun q hq => t.zero q fun h' => hq (sub h'), fun i q hq => t.zero₁ i q fun h' => hq (sub h'), fun i j q hq => t.zero₂ i j q fun h' => hq (sub h'), t.slope, t.slope₁⟩⟩

/-- **A packet for the usual equation.** The coefficients are smooth on the open set `U`, and the history stays in `U`. Then there is a packet along the history with any start width. -/
theorem usual_goes [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U n G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → ι → ℝ} (y : Motion (weak G b a r d V h) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Goes (weak G b a r d V h) T q₀ p M c A := by
  obtain ⟨R, R0, hR⟩ := room Uo y.cont inside
  obtain ⟨L, o, -, e, -, -⟩ := stand_in Uo fine self y.cont (hR R R0 le_rfl)
  obtain ⟨M, c, A, M0, c0, cn, A0, g⟩ := goes_exist o T0 (motion_same e y) even₀ wide
  exact ⟨M, c, A, M0, c0, cn, A0, goes_same (fun s hs => (e s hs).mono fun u ⟨e₁, e₂, e₃, e₄, e₅⟩ => ⟨e₁.symm, e₂.symm, e₃.symm, e₄.symm, e₅.symm⟩) g⟩

/-- The estimate for the usual equation, for any packet along the history and any tube in `U`. -/
theorem usual_any [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U n G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (weak G b a r d V h) T q₀ p) (inside : tube T R q₀ ⊆ U)
    {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (weak G b a r d V h) T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * B + C / √K ^ (n + 1) * w := by
  obtain ⟨L, o, self', e, en, state⟩ := stand_in Uo fine self y.cont inside
  obtain ⟨C, C0, main⟩ := any_time n o self' T0 R0 (motion_same e y) (goes_same e g)
  refine ⟨C, C0, fun K K1 Ψ Ψ₁ Ψ₂ so B B0 hB w hw φ cφ dφ start t ht => ?_⟩
  obtain ⟨Ψ', cΨ', same, ob⟩ := state K Ψ Ψ₁ Ψ₂ so
  have z := fun s (hs : s ∈ Icc 0 T) => seen_same (p := p) (M := M) (c := c) (A := A) R0 K same hs
  rw [← (z t ht).1]
  exact main K K1 Ψ' cΨ' ob B B0 (fun s hs l hl => by rw [(z s hs).2.1 l]; exact hB s hs l hl) w (fun s hs => by rw [(z s hs).2.2]; exact hw s hs) φ cφ
    (fun s hs => by rw [en s (Ioo_subset_Icc_self hs)]; exact dφ s hs) (start.trans (z 0 ⟨le_rfl, T0⟩).1.symm) t ht

/-- The same without the neighbours. -/
theorem usual_any_short [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U 0 G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (weak G b a r d V h) T q₀ p) (inside : tube T R q₀ ⊆ U)
    {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (weak G b a r d V h) T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * w := by
  obtain ⟨L, o, self', e, en, state⟩ := stand_in Uo fine self y.cont inside
  obtain ⟨C, C0, main⟩ := any_time_short o self' T0 R0 (motion_same e y) (goes_same e g)
  refine ⟨C, C0, fun K K1 Ψ Ψ₁ Ψ₂ so w hw φ cφ dφ start t ht => ?_⟩
  obtain ⟨Ψ', cΨ', same, ob⟩ := state K Ψ Ψ₁ Ψ₂ so
  have z := fun s (hs : s ∈ Icc 0 T) => seen_same (p := p) (M := M) (c := c) (A := A) R0 K same hs
  rw [← (z t ht).1]
  exact main K K1 Ψ' cΨ' ob w (fun s hs => by rw [(z s hs).2.2]; exact hw s hs) φ cφ (fun s hs => by rw [en s (Ioo_subset_Icc_self hs)]; exact dφ s hs) (start.trans (z 0 ⟨le_rfl, T0⟩).1.symm) t ht

/-- **The main theorem: the usual equation on an open set.** The equation without time is given on an open set `U` of the heavy variables, in its usual form, with a metric `G`, a shift `b`, a potential `V` and terms `a`, `r`, `d` for the order of the factors. All of them are smooth on `U`, and the energy `h` of the content is self-adjoint on `U`. Nothing is assumed outside `U`, neither about the coefficients nor about the state. Take a history that obeys Hamilton's equations and stays in `U`, and any start width `M₀`.

Then there is a packet `M c A` along the history with this start width. All tubes around the history with a small radius are in `U`. For every tube in `U` there is a constant `C` such that the following holds for every `K ≥ 1` and every state `Ψ` that solves the equation on `U`. What the state says about the content along the history (`told`) follows Schrödinger's equation with the energy `h (q₀ s)`. The error is at most `C / √K` times the answer and its neighbours, and `C / √K ^ (n + 1)` times the weight of the state near the history. -/
theorem usual_time [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U n G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → ι → ℝ} (y : Motion (weak G b a r d V h) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Goes (weak G b a r d V h) T q₀ p M c A ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ U) ∧
      ∀ R, 0 < R → tube T R q₀ ⊆ U → ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ →
        ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
        ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 →
          ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * B + C / √K ^ (n + 1) * w := by
  obtain ⟨M, c, A, M0, c0, cn, A0, g⟩ := usual_goes Uo fine self T0 y inside even₀ wide
  exact ⟨M, c, A, M0, c0, cn, A0, g, room Uo y.cont inside, fun R R0 hR => usual_any Uo fine self T0 R0 y hR g⟩

/-- **The usual equation, without the neighbours.** As in `usual_time`, but the error is at most `C / √K` times the weight of the state near the history, and the number `n` of further orders can be zero. -/
theorem usual_time_short [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U 0 G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T : ℝ} (T0 : 0 ≤ T) {q₀ p : ℝ → ι → ℝ} (y : Motion (weak G b a r d V h) T q₀ p) (inside : ∀ s ∈ Icc 0 T, q₀ s ∈ U)
    {M₀ : ι → ι → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : ι → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) :
    ∃ M c A, M 0 = M₀ ∧ c 0 = 1 ∧ (∀ s, c s ≠ 0) ∧ A 0 = 0 ∧ Goes (weak G b a r d V h) T q₀ p M c A ∧ (∃ R₀, 0 < R₀ ∧ ∀ R, 0 < R → R ≤ R₀ → tube T R q₀ ⊆ U) ∧
      ∀ R, 0 < R → tube T R q₀ ⊆ U → ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
        ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ C / √K * w := by
  obtain ⟨M, c, A, M0, c0, cn, A0, g⟩ := usual_goes Uo fine self T0 y inside even₀ wide
  exact ⟨M, c, A, M0, c0, cn, A0, g, room Uo y.cont inside, fun R R0 hR => usual_any_short Uo fine self T0 R0 y hR g⟩

/-- **The usual equation, with the error measured by the answer.** As in `any_time_part`, for a state that solves the usual equation on `U`, for any packet along the history and any tube in `U`. -/
theorem usual_time_part [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U n G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (weak G b a r d V h) T q₀ p) (inside : tube T R q₀ ⊆ U)
    {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (weak G b a r d V h) T q₀ p M c A) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ → told K R q₀ p M c A Ψ 0 ≠ 0 →
      ∀ β, 0 ≤ β → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ β * ‖told K R q₀ p M c A Ψ 0‖) → ∀ m, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ m * ‖told K R q₀ p M c A Ψ 0‖) →
      ∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 →
        Follows T (C * β / √K + C * m / √K ^ (n + 1)) (told K R q₀ p M c A Ψ) φ := by
  obtain ⟨C, C0, main⟩ := usual_any Uo fine self T0 R0 y inside g
  refine ⟨C, C0, fun K K1 Ψ Ψ₁ Ψ₂ so some β β0 hb m hm φ cφ dφ start => follows (H := fun s => h (q₀ s)) (fun s hs => self _ (inside (path_in hs))) cφ dφ start some fun t ht => ?_⟩
  exact (main K K1 Ψ Ψ₁ Ψ₂ so _ (by positivity) hb _ hm φ cφ dφ start t ht).trans_eq (by ring)
end

#print axioms pull
#print axioms slopes_path
#print axioms rate_cont
#print axioms phase_exist
#print axioms width_exist
#print axioms goes_exist
#print axioms any_time_short
#print axioms keeps
#print axioms directions
#print axioms follows
#print axioms any_time_part
#print axioms room
#print axioms path_in
#print axioms alike_slopes
#print axioms motion_same
#print axioms goes_same
#print axioms seen_same
#print axioms stand_in
#print axioms usual_goes
#print axioms usual_any
#print axioms usual_any_short
#print axioms usual_time
#print axioms usual_time_short
#print axioms usual_time_part
end Anygoes
