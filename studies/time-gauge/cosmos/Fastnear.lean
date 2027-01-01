import Nearstarts
import Longway

/- **Starts near one size of space with large momenta have little weight, however thin the slab is.**

`Longway.Fast` bounds the weight of the starts with large momenta by the slopes of the state in all sizes at once. For starts in a thin slab of sizes this is not enough: the slab holds only the part `d` of the state, so the bound for the momenta would have to grow when `d` gets smaller, and the histories that are good would last a shorter time.

**What is proved.** `fast_near`: for starts with sizes within `d` of `a₀` the weight of those with momenta above `ρ` is at most `6 C / ρ²` times the state and its slopes in the slab of sizes within `2 d`, and an error that is small for large `K`. So one `ρ` serves all `d`. The state is cut off outside the slab (`shade`), and `Longway.Fast` is used for what is left. A packet is only about `1 / √K` wide, so for large `K` the starts see nearly nothing of what was cut off.

**What this does not show.** How large `K` has to be depends on `d`. The state has to have its slopes everywhere. -/
namespace Fastnear
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Goodwave Historywave Anypart Manystarts Manytones Mostof Mostgood Everyfield Fieldlocal Fieldbalance Nearsize Nearstarts

variable {n : ℕ}

/-! ### The part of the sizes near `a₀` -/

/-- A number that is 1 within `d` of `a₀` and falls to 0 at the distance `2 d`, with a continuous slope. -/
noncomputable def fade (a₀ d u : ℝ) : ℝ := cut (2 * d) ((u - a₀) ^ 2)

/-- Its slope. -/
noncomputable def fade₁ (a₀ d u : ℝ) : ℝ := cut₁ (2 * d) ((u - a₀) ^ 2) * (2 * (u - a₀))

theorem fade_moves (a₀ d u : ℝ) : HasDerivAt (fade a₀ d) (fade₁ a₀ d u) u := by
  have h : HasDerivAt (fun u : ℝ => (u - a₀) ^ 2) (2 * (u - a₀)) u := by simpa using ((hasDerivAt_id u).sub_const a₀).pow 2
  exact (cut_moves (2 * d) ((u - a₀) ^ 2)).comp u h

theorem fade_cont (a₀ d : ℝ) : Continuous (fade a₀ d) := (cut_cont _).comp (by fun_prop)

theorem fade₁_cont (a₀ d : ℝ) : Continuous (fade₁ a₀ d) := ((cut₁_cont _).comp (by fun_prop)).mul (by fun_prop)

theorem fade_near {a₀ d u : ℝ} (d0 : 0 < d) (h : |u - a₀| ≤ d) : fade a₀ d u = 1 := by
  refine (cut_near (by positivity) ?_).1
  have := sq_le_sq' (by linarith [abs_le.mp h]) (abs_le.mp h).2
  nlinarith

theorem fade_far {a₀ d u : ℝ} (d0 : 0 < d) (h : 2 * d < |u - a₀|) : fade a₀ d u = 0 ∧ fade₁ a₀ d u = 0 := by
  have s : (2 * d) ^ 2 ≤ (u - a₀) ^ 2 := by rw [← sq_abs (u - a₀)]; exact pow_le_pow_left₀ (by positivity) h.le 2
  obtain ⟨z, z₁, -⟩ := cut_far (by positivity : 0 < 2 * d) s
  exact ⟨z, by rw [fade₁, z₁, zero_mul]⟩

theorem fade_le (a₀ d u : ℝ) : |fade a₀ d u| ≤ 1 := (cut_le _ _).1

theorem fade₁_le {d : ℝ} (d0 : 0 < d) (a₀ u : ℝ) : |fade₁ a₀ d u| ≤ 18 / d := by
  rcases lt_or_ge (2 * d) |u - a₀| with h | h
  · rw [(fade_far d0 h).2, abs_zero]; positivity
  · have c := (cut_le (2 * d) ((u - a₀) ^ 2)).2.1
    rw [fade₁, abs_mul, abs_mul, abs_two]
    refine (mul_le_mul c (by linarith : 2 * |u - a₀| ≤ 4 * d) (by positivity) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring

theorem fade_steps {d : ℝ} (d0 : 0 < d) (a₀ u w : ℝ) : |fade a₀ d u - fade a₀ d w| ≤ 18 / d * |u - w| :=
  (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (fade_moves a₀ d x).hasDerivWithinAt) (fun x _ => fade₁_le d0 a₀ x) (mem_univ w) (mem_univ u)

section
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The state, cut off outside the slab of sizes within `2 d` of `a₀`. -/
noncomputable def shade (a₀ d : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (q : Fin (n + 1) → ℝ) : W := (fade a₀ d (q 0) : ℂ) • Ψ q

/-- The slopes of what is left. -/
noncomputable def shade₁ (a₀ d : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W) (i : Fin (n + 1)) (q : Fin (n + 1) → ℝ) : W := (fade a₀ d (q 0) : ℂ) • Ψ₁ i q + ((fade₁ a₀ d (q 0) * (along i : Fin (n + 1) → ℝ) 0 : ℝ) : ℂ) • Ψ q

variable {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W}

theorem shade_cont (a₀ d : ℝ) (c : Continuous Ψ) : Continuous (shade a₀ d Ψ) := (Complex.continuous_ofReal.comp ((fade_cont a₀ d).comp (continuous_apply 0))).smul c

theorem shade₁_cont (a₀ d : ℝ) (c : Continuous Ψ) (c₁ : ∀ i, Continuous (Ψ₁ i)) (i : Fin (n + 1)) : Continuous (shade₁ a₀ d Ψ Ψ₁ i) :=
  ((Complex.continuous_ofReal.comp ((fade_cont a₀ d).comp (continuous_apply 0))).smul (c₁ i)).add ((Complex.continuous_ofReal.comp (((fade₁_cont a₀ d).comp (continuous_apply 0)).mul continuous_const)).smul c)

theorem shade_slope (a₀ d : ℝ) {i : Fin (n + 1)} (s : SlopeOn univ (along i) Ψ (Ψ₁ i)) : SlopeOn univ (along i) (shade a₀ d Ψ) (shade₁ a₀ d Ψ Ψ₁ i) := fun q hq => by
  have l : HasDerivAt (fun t : ℝ => q 0 + t * (along i : Fin (n + 1) → ℝ) 0) ((along i : Fin (n + 1) → ℝ) 0) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((along i : Fin (n + 1) → ℝ) 0)).const_add (q 0)
  have f : HasDerivAt (fun t : ℝ => fade a₀ d (q 0 + t * (along i : Fin (n + 1) → ℝ) 0)) (fade₁ a₀ d (q 0) * (along i : Fin (n + 1) → ℝ) 0) 0 := by
    have h := fade_moves a₀ d (q 0 + 0 * (along i : Fin (n + 1) → ℝ) 0)
    have := h.comp (0 : ℝ) l
    rwa [zero_mul, add_zero] at this
  have h := f.ofReal_comp.smul (s q hq)
  simp only [zero_mul, add_zero, zero_smul] at h
  exact h

/-- **What is left, with its slopes, is at most three times the state with its slopes**, and outside the slab it is zero. -/
theorem shade_less {K d : ℝ} (K1 : 1 ≤ K) (d0 : 0 < d) (hK : 18 ≤ K * d) (a₀ : ℝ) (q : Fin (n + 1) → ℝ) :
    (∑ i, ‖(K : ℂ)⁻¹ • shade₁ a₀ d Ψ Ψ₁ i q‖ ^ 2) + K⁻¹ * ‖shade a₀ d Ψ q‖ ^ 2 ≤ 3 * full K⁻¹ Ψ Ψ₁ q ∧
      (2 * d < |q 0 - a₀| → (∑ i, ‖(K : ℂ)⁻¹ • shade₁ a₀ d Ψ Ψ₁ i q‖ ^ 2) + K⁻¹ * ‖shade a₀ d Ψ q‖ ^ 2 = 0) := by
  have K0 : 0 < K := by linarith
  have nK : ‖(K : ℂ)⁻¹‖ = K⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos K0]
  constructor
  · have f1 := fade_le a₀ d (q 0)
    have g1 : K⁻¹ * |fade₁ a₀ d (q 0)| ≤ 1 := by
      rw [inv_mul_le_iff₀ K0, mul_one]
      refine (fade₁_le d0 a₀ (q 0)).trans ?_
      rw [div_le_iff₀ d0]; exact hK
    have each : ∀ i, ‖(K : ℂ)⁻¹ • shade₁ a₀ d Ψ Ψ₁ i q‖ ^ 2 ≤ 2 * (K⁻¹ ^ 2 * ‖Ψ₁ i q‖ ^ 2) + 2 * (((along i : Fin (n + 1) → ℝ) 0) ^ 2 * ‖Ψ q‖ ^ 2) := fun i => by
      have s : ‖(K : ℂ)⁻¹ • shade₁ a₀ d Ψ Ψ₁ i q‖ ≤ K⁻¹ * ‖Ψ₁ i q‖ + |(along i : Fin (n + 1) → ℝ) 0| * ‖Ψ q‖ := by
        rw [norm_smul, nK, shade₁]
        refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_pos.mpr K0).le).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_add]
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) f1) (inv_pos.mpr K0).le) ?_
        have := mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ |(along i : Fin (n + 1) → ℝ) 0| * ‖Ψ q‖)
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) s 2).trans (add_sq_le.trans (le_of_eq ?_))
      rw [mul_pow, mul_pow, sq_abs]; ring
    have one : ∑ i, ((along i : Fin (n + 1) → ℝ) 0) ^ 2 = 1 := by
      rw [Fin.sum_univ_succ]
      simp [along]
    have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, one, one_mul] at sum
    have low : K⁻¹ * ‖shade a₀ d Ψ q‖ ^ 2 ≤ ‖Ψ q‖ ^ 2 := by
      have h : ‖shade a₀ d Ψ q‖ ≤ ‖Ψ q‖ := by
        rw [shade, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) f1
      exact (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ K1)).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
    unfold full
    have : 0 ≤ K⁻¹ ^ 2 * ∑ i, ‖Ψ₁ i q‖ ^ 2 := by positivity
    linarith
  · intro h
    obtain ⟨z, z₁⟩ := fade_far d0 h
    simp [shade, shade₁, z, z₁]

/-- The integral of what is left, with its slopes. -/
theorem shade_sum {K d : ℝ} (K1 : 1 ≤ K) (d0 : 0 < d) (hK : 18 ≤ K * d) (a₀ α β r₂ : ℝ) (c : Continuous Ψ) (c₁ : ∀ i, Continuous (Ψ₁ i)) :
    (∑ i, ∫ q in box α β r₂, ‖(K : ℂ)⁻¹ • shade₁ a₀ d Ψ Ψ₁ i q‖ ^ 2) + K⁻¹ * ∫ q in box α β r₂, ‖shade a₀ d Ψ q‖ ^ 2 ≤ 3 * ∫ q in box (a₀ - 2 * d) (a₀ + 2 * d) r₂, full K⁻¹ Ψ Ψ₁ q := by
  have cB : IsCompact (box α β r₂ : Set (Fin (n + 1) → ℝ)) := Everyfield.box_compact α β r₂
  have cs := shade_cont a₀ d c
  have cs₁ := fun i => shade₁_cont a₀ d c c₁ i
  have i₁ : ∀ i, IntegrableOn (fun q => ‖(K : ℂ)⁻¹ • shade₁ a₀ d Ψ Ψ₁ i q‖ ^ 2) (box α β r₂) := fun i => (((cs₁ i).const_smul _).norm.pow 2).continuousOn.integrableOn_compact cB
  have i₀ : IntegrableOn (fun q => K⁻¹ * ‖shade a₀ d Ψ q‖ ^ 2) (box α β r₂) := (continuous_const.mul (cs.norm.pow 2)).continuousOn.integrableOn_compact cB
  have cf : Continuous (full K⁻¹ Ψ Ψ₁) := (continuous_const.mul (continuous_finset_sum _ fun i _ => (c₁ i).norm.pow 2)).add (c.norm.pow 2)
  have f0 := Fieldwide.full_pos K⁻¹ Ψ Ψ₁
  have cg : Continuous fun q => (∑ i, ‖(K : ℂ)⁻¹ • shade₁ a₀ d Ψ Ψ₁ i q‖ ^ 2) + K⁻¹ * ‖shade a₀ d Ψ q‖ ^ 2 := (continuous_finset_sum _ fun i _ => ((cs₁ i).const_smul _).norm.pow 2).add (continuous_const.mul (cs.norm.pow 2))
  rw [← integral_finset_sum _ fun i _ => i₁ i, ← integral_const_mul, ← integral_add (integrable_finset_sum _ fun i _ => i₁ i) i₀]
  have mS : IsClosed {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 2 * d} := isClosed_le (by fun_prop) continuous_const
  have cBS : IsCompact (box α β r₂ ∩ {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 2 * d}) := cB.inter_right mS
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero cB.measurableSet (inter_subset_left : box α β r₂ ∩ {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 2 * d} ⊆ box α β r₂) fun q hq => (shade_less K1 d0 hK a₀ q).2 (not_le.mp fun h => hq.2 ⟨hq.1, h⟩)]
  have sub : box α β r₂ ∩ {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 2 * d} ⊆ box (a₀ - 2 * d) (a₀ + 2 * d) r₂ := fun q hq => by
    have := abs_le.mp (show |q 0 - a₀| ≤ 2 * d from hq.2)
    exact ⟨⟨by linarith, by linarith⟩, hq.1.2⟩
  have le := integral_mono (μ := volume.restrict (box α β r₂ ∩ {q : Fin (n + 1) → ℝ | |q 0 - a₀| ≤ 2 * d})) (cg.continuousOn.integrableOn_compact cBS) ((continuous_const.mul cf).continuousOn.integrableOn_compact cBS) fun q => (shade_less (Ψ := Ψ) (Ψ₁ := Ψ₁) K1 d0 hK a₀ q).1
  rw [integral_const_mul] at le
  exact le.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set (cf.continuousOn.integrableOn_compact (Everyfield.box_compact _ _ _)) (.of_forall f0) sub.eventuallyLE) (by norm_num))

/-- **The starts near `a₀` see hardly anything of what was cut off.** -/
theorem rest_small [CompleteSpace W] {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (pos : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (Fin (n + 1) → ℝ) → W, Continuous Ψ → ∀ (a₀ d : ℝ), 0 < d → ∀ (s₀ k₀ : Fin (n + 1) → ℝ) (B : Set (Fin (n + 1) → ℝ)), IsCompact B → ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)),
      (∀ z ∈ F, |spot K s₀ z.1 0 - a₀| ≤ d ∧ {q | far (q - spot K s₀ z.1) ≤ R ^ 2} ⊆ B) →
        ∑ z ∈ F, ‖begun K R M₀ Ψ (spot K s₀ z.1) (push K R k₀ z.2) [] - begun K R M₀ (shade a₀ d Ψ) (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ C / (d ^ 2 * K) * ∫ q in B, ‖Ψ q‖ ^ 2 := by
  obtain ⟨C, C0, win⟩ := Wholeweight.windows (W := W) pos R0
  refine ⟨C * 324, by positivity, fun K K1 Ψ cΨ a₀ d d0 s₀ k₀ B cB F hF => ?_⟩
  have K0 : 0 < K := by linarith
  have cc : Continuous fun q : Fin (n + 1) → ℝ => fade a₀ d (q 0) := (fade_cont a₀ d).comp (continuous_apply 0)
  obtain ⟨H, hH⟩ : ∃ H : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℂ, H = fun a x => (cut R (far x) : ℂ) * (1 - fade a₀ d ((a + x) 0) : ℝ) := ⟨_, rfl⟩
  have back : ∀ a q : Fin (n + 1) → ℝ, a + (q - a) = q := fun a q => by abel
  have cH : ∀ a, Continuous fun q => H a (q - a) := fun a => by
    simp only [hH, back]
    exact (Wholeweight.cut_back R a).mul (Complex.continuous_ofReal.comp (continuous_const.sub cc))
  have two := win K K1 Ψ s₀ k₀ F B cB.measurableSet ((cΨ.norm.pow 2).continuousOn.integrableOn_compact cB) (fun z hz => (hF z hz).2) H (fun z _ => (cH _).smul cΨ) (fun a x hx => by rw [hH]; simp [(cut_far R0 hx).1]) (18 / d) (by positivity) 1 le_rfl (fun z hz x _ => by
    have c := (cut_le R (far x)).1
    have s := fade_steps d0 a₀ (spot K s₀ z.1 0) ((spot K s₀ z.1 + x) 0)
    rw [fade_near d0 (hF z hz).1] at s
    have e : |spot K s₀ z.1 0 - (spot K s₀ z.1 + x) 0| = |x 0| := by rw [Pi.add_apply, sub_add_cancel_left, abs_neg]
    rw [e] at s
    rw [hH, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, pow_one]
    exact (mul_le_of_le_one_left (abs_nonneg _) c).trans (s.trans (mul_le_mul_of_nonneg_left (one_le x 0) (by positivity))))
  have same : ∀ a k : Fin (n + 1) → ℝ, begun K R M₀ Ψ a k [] - begun K R M₀ (shade a₀ d Ψ) a k [] = ∫ q, (Wholeweight.glow K M₀ k (q - a) * H a (q - a)) • Ψ q := fun a k => by
    have cg : Continuous fun q => Wholeweight.glow K M₀ k (q - a) := (Wholeweight.glow_cont K M₀ k).comp (by fun_prop)
    have out : ∀ q, (∃ i, R < |q i - a i|) → (cut R (far (q - a)) : ℂ) = 0 := fun q hq => by rw [(cut_far R0 (box_far R0 (x := q - a) hq)).1]; simp
    have i₁ : Integrable fun q => (Wholeweight.glow K M₀ k (q - a) * (cut R (far (q - a)) : ℂ)) • Ψ q := box_integrable (δ := R) (a := a) ((cg.mul (Wholeweight.cut_back R a)).smul cΨ) fun q hq => by rw [out q hq, mul_zero, zero_smul]
    have i₂ : Integrable fun q => (Wholeweight.glow K M₀ k (q - a) * (cut R (far (q - a)) : ℂ)) • shade a₀ d Ψ q := box_integrable (δ := R) (a := a) ((cg.mul (Wholeweight.cut_back R a)).smul (shade_cont a₀ d cΨ)) fun q hq => by rw [out q hq, mul_zero, zero_smul]
    rw [Wholeweight.begun_glow, Wholeweight.begun_glow, ← integral_sub i₁ i₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [hH, back, shade]
    rw [smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  simp only [same]
  refine two.trans (le_of_eq ?_)
  rw [pow_one]
  field_simp
  ring

/-- **Starts near `a₀` with large momenta have little weight.** `C` is the number of `Longway.Fast`. The starts in `F` have sizes within `d` of `a₀` and momenta above `ρ`, and their windows are in the large box. Their weight is at most `6 C / ρ²` times the state with its slopes in the slab of sizes within `2 d` of `a₀`, and a part of the whole state that is small for large `K`. The number `C₂` depends on the space `W`. -/
theorem fast_near [CompleteSpace W] {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (pos : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j) {R : ℝ} (R0 : 0 < R) :
    ∃ C₂, 0 ≤ C₂ ∧ ∀ C, 0 ≤ C → Longway.Fast W M₀ R C → ∀ ρ, 0 < ρ → ∀ K, 1 ≤ K → ∀ d, 0 < d → 18 ≤ K * d → ∀ (Ψ : (Fin (n + 1) → ℝ) → W) (Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W), Continuous Ψ → (∀ i, Continuous (Ψ₁ i)) → (∀ i, SlopeOn univ (along i) Ψ (Ψ₁ i)) →
      ∀ (a₀ α β r₂ : ℝ) (s₀ k₀ : Fin (n + 1) → ℝ) (F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ))),
      (∀ z ∈ F, |spot K s₀ z.1 0 - a₀| ≤ d ∧ {q | far (q - spot K s₀ z.1) ≤ R ^ 2} ⊆ box α β r₂ ∧ ρ ^ 2 < ∑ i, push K R k₀ z.2 i ^ 2) →
        ∑ z ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ z) ≤ 6 * C / ρ ^ 2 * (∫ q in box (a₀ - 2 * d) (a₀ + 2 * d) r₂, full K⁻¹ Ψ Ψ₁ q) + C₂ / (d ^ 2 * K) * ∫ q in box α β r₂, ‖Ψ q‖ ^ 2 := by
  obtain ⟨C₂, C₂0, small⟩ := rest_small (W := W) pos R0
  refine ⟨2 * C₂, by positivity, fun C C0 fast ρ ρ0 K K1 d d0 hK Ψ Ψ₁ cΨ cΨ₁ sl a₀ α β r₂ s₀ k₀ F hF => ?_⟩
  have cB : IsCompact (box α β r₂ : Set (Fin (n + 1) → ℝ)) := Everyfield.box_compact α β r₂
  have cs := shade_cont a₀ d cΨ
  have cs₁ := fun i => shade₁_cont a₀ d cΨ cΨ₁ i
  have b := small K K1 Ψ cΨ a₀ d d0 s₀ k₀ _ cB F fun z hz => ⟨(hF z hz).1, (hF z hz).2.1⟩
  have a := (fast K K1 univ (shade a₀ d Ψ) (shade₁ a₀ d Ψ Ψ₁) isOpen_univ cs (fun i => (cs₁ i).continuousOn) (fun i => shade_slope a₀ d (sl i)) s₀ k₀ F _ cB.measurableSet (subset_univ _) ((cs.norm.pow 2).continuousOn.integrableOn_compact cB) (fun i => ((cs₁ i).norm.pow 2).continuousOn.integrableOn_compact cB) fun z hz => (hF z hz).2.1).trans (mul_le_mul_of_nonneg_left (shade_sum K1 d0 hK a₀ α β r₂ cΨ cΨ₁) C0)
  have low : ρ ^ 2 * ∑ z ∈ F, ‖begun K R M₀ (shade a₀ d Ψ) (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 ≤ ∑ z ∈ F, (∑ i, push K R k₀ z.2 i ^ 2) * ‖begun K R M₀ (shade a₀ d Ψ) (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hF z hz).2.2.le (sq_nonneg _)
  have a' := (le_div_iff₀' (by positivity : 0 < ρ ^ 2)).mpr (low.trans a)
  have split : ∀ z ∈ F, heft K R M₀ Ψ (start K R s₀ k₀ z) ≤ 2 * ‖begun K R M₀ (shade a₀ d Ψ) (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 + 2 * ‖begun K R M₀ Ψ (spot K s₀ z.1) (push K R k₀ z.2) [] - begun K R M₀ (shade a₀ d Ψ) (spot K s₀ z.1) (push K R k₀ z.2) []‖ ^ 2 := fun z _ => by
    have t := norm_add_le (begun K R M₀ (shade a₀ d Ψ) (spot K s₀ z.1) (push K R k₀ z.2) []) (begun K R M₀ Ψ (spot K s₀ z.1) (push K R k₀ z.2) [] - begun K R M₀ (shade a₀ d Ψ) (spot K s₀ z.1) (push K R k₀ z.2) [])
    rw [add_sub_cancel] at t
    exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans (add_sq_le.trans (le_of_eq (by ring)))
  refine (Finset.sum_le_sum split).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left a' zero_le_two) (mul_le_mul_of_nonneg_left b zero_le_two)).trans (le_of_eq ?_)
  ring
end

#print axioms fade_moves
#print axioms fade_cont
#print axioms fade₁_cont
#print axioms fade_near
#print axioms fade_far
#print axioms fade_le
#print axioms fade₁_le
#print axioms fade_steps
#print axioms shade_cont
#print axioms shade₁_cont
#print axioms shade_slope
#print axioms shade_less
#print axioms shade_sum
#print axioms rest_small
#print axioms fast_near
end Fastnear
