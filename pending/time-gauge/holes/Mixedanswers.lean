import Mixedholes

/- **Every question about the content is answered as in a mixture of black holes.**

`Mixedholes` shows that a state without time with quick waves on its edges is the sum of the waves of its stories. This file asks the state about the content.

* Ask any question `A` about the content, together with any ranges of the two sizes of space. The answer is the sum of the answers in the single stories, up to `C ‖A‖ (ε + 1 / κ)` (`answers`). So for these questions the different black holes do not disturb each other. Questions that see the sizes as finely as `1 / κ`, for example many narrow strips of sizes, still show that the state is a sum (`Sumshows`), unless the content tells the black holes apart (`Finely`, `Clockapart`).
* For given momenta the states fix the stories for large `κ` (`only_these`). If two families with the same momenta are both close to the same states for arbitrarily large `κ`, they are equal. At one fixed `κ` the splitting is not unique.

The reason is that two waves with different momenta turn against each other, and this averages out over each range of sizes (`turning`, `apart`).

What this does not show. There are finitely many waves. Their amplitudes stay the same while `κ` grows, and at each pair of sizes their momenta are different. The ranges of sizes stay the same while `κ` grows too. At the same sizes the content can have different ages in different stories. -/
namespace Mixedanswers
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Heavyroad Heavystates Mixedholes Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section apart

/-- **Quick turning averages out.** `θ` is the phase, and its slope is never zero. `g` is the amplitude divided by this slope. -/
theorem turning {κ a b P Q : ℝ} (κ0 : 0 < κ) (ab : a ≤ b) {θ θ' : ℝ → ℝ} {g g' : ℝ → ℂ} (θc : Continuous θ) (θc' : Continuous θ') (gc : Continuous g) (gc' : Continuous g')
    (dθ : ∀ c ∈ Ioo a b, HasDerivAt θ (θ' c) c) (dg : ∀ c ∈ Ioo a b, HasDerivAt g (g' c) c) (hP : ∀ c ∈ Icc a b, ‖g c‖ ≤ P) (hQ : ∀ c ∈ Icc a b, ‖g' c‖ ≤ Q) :
    ‖∫ c in a..b, turn (κ * θ c) * (θ' c * g c)‖ ≤ (2 * P + (b - a) * Q) / κ := by
  have tu : Continuous fun c => turn (κ * θ c) := (Lawstands.turn_cont κ).comp θc
  have r1 : Continuous fun c => turn (κ * θ c) * (θ' c * g c) := tu.mul ((Complex.continuous_ofReal.comp θc').mul gc)
  have r2 : Continuous fun c => turn (κ * θ c) * g' c := tu.mul gc'
  have d : ∀ c ∈ Ioo a b, HasDerivAt (fun c => turn (κ * θ c) * g c) ((Complex.I * κ) * (turn (κ * θ c) * (θ' c * g c)) + turn (κ * θ c) * g' c) c := fun c hc => by
    refine ((spin (κ := κ) (dθ c hc)).mul (dg c hc)).congr_deriv ?_
    push_cast
    ring
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab (tu.mul gc).continuousOn d (((continuous_const.mul r1).add r2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((continuous_const.mul r1).intervalIntegrable _ _) (r2.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at i
  have n : κ * ‖∫ c in a..b, turn (κ * θ c) * (θ' c * g c)‖ = ‖(Complex.I * κ) * ∫ c in a..b, turn (κ * θ c) * (θ' c * g c)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg κ0.le]
  have e : (Complex.I * κ) * ∫ c in a..b, turn (κ * θ c) * (θ' c * g c) = turn (κ * θ b) * g b - turn (κ * θ a) * g a - ∫ c in a..b, turn (κ * θ c) * g' c := by linear_combination i
  have l : ‖∫ c in a..b, turn (κ * θ c) * g' c‖ ≤ (b - a) * Q := by
    refine (intervalIntegral.norm_integral_le_integral_norm ab).trans ((intervalIntegral.integral_mono_on ab (r2.norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun c hc => ?_).trans (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])))
    rw [norm_mul, turn_norm, one_mul]
    exact hQ c hc
  have pa := hP a (left_mem_Icc.mpr ab)
  have pb := hP b (right_mem_Icc.mpr ab)
  rw [le_div_iff₀ κ0, mul_comm, n, e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) l)
  rw [norm_mul, norm_mul, turn_norm, turn_norm, one_mul, one_mul]
  linarith

/-- The turning factors of two waves. -/
theorem cross (κ x y : ℝ) (A : W →L[ℂ] W) (u v : W) : ⟪turn (κ * x) • u, A (turn (κ * y) • v)⟫_ℂ = turn (κ * (y - x)) * ⟪u, A v⟫_ℂ := by
  have e : (starRingEnd ℂ) (turn (κ * x)) * turn (κ * y) = turn (κ * (y - x)) := by
    have c : (starRingEnd ℂ) (turn (κ * x)) = turn (-(κ * x)) := by
      rw [turn, turn, ← Complex.exp_conj]
      congr 1
      simp
    rw [c, ← turn_add]
    congr 1
    ring
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, e]

theorem ask_le (A : W →L[ℂ] W) {X Y : ℝ} {u v : W} (hu : ‖u‖ ≤ X) (hv : ‖v‖ ≤ Y) : ‖⟪u, A v⟫_ℂ‖ ≤ ‖A‖ * (X * Y) := by
  have X0 := (norm_nonneg _).trans hu
  calc _ ≤ ‖u‖ * ‖A v‖ := norm_inner_le_norm _ _
    _ ≤ X * (‖A‖ * Y) := mul_le_mul hu ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) (norm_nonneg _) X0
    _ = _ := by ring

/-- **Two waves with different momenta do not disturb each other.** Ask any question `A` about the content. The part of the answer that belongs to both waves is small like `1 / κ`, at each size of the sphere and for any range of the other size. -/
theorem apart {T c₀ c₁ : ℝ} {σ τ σc τc σcc τcc : ℝ → ℝ → ℝ} {χ η χc ηc : ℝ → ℝ → W} (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁)
    (a : Continuous fun p : ℝ × ℝ => σ p.1 p.2) (a₁ : Continuous fun p : ℝ × ℝ => σc p.1 p.2) (a₂ : Continuous fun p : ℝ × ℝ => σcc p.1 p.2)
    (b : Continuous fun p : ℝ × ℝ => τ p.1 p.2) (b₁ : Continuous fun p : ℝ × ℝ => τc p.1 p.2) (b₂ : Continuous fun p : ℝ × ℝ => τcc p.1 p.2)
    (x : Continuous fun p : ℝ × ℝ => χ p.1 p.2) (x₁ : Continuous fun p : ℝ × ℝ => χc p.1 p.2) (y : Continuous fun p : ℝ × ℝ => η p.1 p.2) (y₁ : Continuous fun p : ℝ × ℝ => ηc p.1 p.2)
    (da : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (σ s) (σc s c) c) (da₁ : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (σc s) (σcc s c) c)
    (db : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (τ s) (τc s c) c) (db₁ : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (τc s) (τcc s c) c)
    (dx : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (χ s) (χc s c) c) (dy : ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (η s) (ηc s c) c)
    (ne : ∀ s c, σc s c ≠ τc s c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ, 0 < κ → ∀ A : W →L[ℂ] W, ∀ s ∈ Icc 0 T, ∀ u v, c₀ ≤ u → u ≤ v → v ≤ c₁ → ‖∫ c in u..v, ⟪wave κ σ χ s c, A (wave κ τ η s c)⟫_ℂ‖ ≤ C * ‖A‖ / κ := by
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  have l₀ : ((0 : ℝ), c₀) ∈ Icc 0 T ×ˢ Icc c₀ c₁ := ⟨left_mem_Icc.mpr T0, left_mem_Icc.mpr c01⟩
  have ne' : ∀ s c, τc s c - σc s c ≠ 0 := fun s c => sub_ne_zero.mpr (ne s c).symm
  have J : Continuous fun p : ℝ × ℝ => (τc p.1 p.2 - σc p.1 p.2)⁻¹ := (b₁.sub a₁).inv₀ fun p => ne' _ _
  have J' : Continuous fun p : ℝ × ℝ => -(τcc p.1 p.2 - σcc p.1 p.2) / (τc p.1 p.2 - σc p.1 p.2) ^ 2 := (b₂.sub a₂).neg.div ((b₁.sub a₁).pow 2) fun p => pow_ne_zero 2 (ne' _ _)
  obtain ⟨j, hj⟩ := k.exists_bound_of_continuousOn J.continuousOn
  obtain ⟨j', hj'⟩ := k.exists_bound_of_continuousOn J'.continuousOn
  obtain ⟨X, hX⟩ := k.exists_bound_of_continuousOn x.continuousOn
  obtain ⟨X', hX'⟩ := k.exists_bound_of_continuousOn x₁.continuousOn
  obtain ⟨Y, hY⟩ := k.exists_bound_of_continuousOn y.continuousOn
  obtain ⟨Y', hY'⟩ := k.exists_bound_of_continuousOn y₁.continuousOn
  have j0 := (norm_nonneg _).trans (hj _ l₀)
  have j0' := (norm_nonneg _).trans (hj' _ l₀)
  have X0 := (norm_nonneg _).trans (hX _ l₀)
  have X0' := (norm_nonneg _).trans (hX' _ l₀)
  have Y0 := (norm_nonneg _).trans (hY _ l₀)
  have Y0' := (norm_nonneg _).trans (hY' _ l₀)
  have d0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  refine ⟨2 * (j * (X * Y)) + (c₁ - c₀) * (j' * (X * Y) + j * (X' * Y + X * Y')), by positivity, fun κ κ0 A s hs u v hu uv hv => ?_⟩
  have ro : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → Continuous (f s) := fun hf => by
    have := hf.comp (Continuous.prodMk_right s)
    exact this
  have rw' : ∀ {f : ℝ → ℝ → W}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → Continuous (f s) := fun hf => by
    have := hf.comp (Continuous.prodMk_right s)
    exact this
  have sub : Icc u v ⊆ Icc c₀ c₁ := Icc_subset_Icc hu hv
  have sub' : Ioo u v ⊆ Ioo c₀ c₁ := Ioo_subset_Ioo hu hv
  have q : ∀ {f g : ℝ → ℝ → W}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → (Continuous fun p : ℝ × ℝ => g p.1 p.2) → Continuous fun c => ⟪f s c, A (g s c)⟫_ℂ := fun hf hg => (rw' hf).inner (𝕜 := ℂ) (A.continuous.comp (rw' hg))
  have jc : Continuous fun c => (((τc s c - σc s c)⁻¹ : ℝ) : ℂ) := by
    have := (Complex.continuous_ofReal.comp J).comp (Continuous.prodMk_right s)
    exact this
  have jc' : Continuous fun c => ((-(τcc s c - σcc s c) / (τc s c - σc s c) ^ 2 : ℝ) : ℂ) := by
    have := (Complex.continuous_ofReal.comp J').comp (Continuous.prodMk_right s)
    exact this
  have t := turning (κ := κ) (θ := fun c => τ s c - σ s c) (θ' := fun c => τc s c - σc s c) (g := fun c => (((τc s c - σc s c)⁻¹ : ℝ) : ℂ) * ⟪χ s c, A (η s c)⟫_ℂ)
    (g' := fun c => ((-(τcc s c - σcc s c) / (τc s c - σc s c) ^ 2 : ℝ) : ℂ) * ⟪χ s c, A (η s c)⟫_ℂ + (((τc s c - σc s c)⁻¹ : ℝ) : ℂ) * (⟪χ s c, A (ηc s c)⟫_ℂ + ⟪χc s c, A (η s c)⟫_ℂ))
    (P := j * (‖A‖ * (X * Y))) (Q := j' * (‖A‖ * (X * Y)) + j * (‖A‖ * (X * Y') + ‖A‖ * (X' * Y))) κ0 uv
    ((ro b).sub (ro a)) ((ro b₁).sub (ro a₁)) (jc.mul (q x y)) ((jc'.mul (q x y)).add (jc.mul ((q x y₁).add (q x₁ y))))
    (fun c hc => (db s hs c (sub' hc)).sub (da s hs c (sub' hc)))
    (fun c hc => by
      have i := (((db₁ s hs c (sub' hc)).sub (da₁ s hs c (sub' hc))).inv (ne' s c)).ofReal_comp
      have m := (dx s hs c (sub' hc)).inner ℂ ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt c (dy s hs c (sub' hc)))
      exact i.mul m)
    (fun c hc => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hj (s, c) ⟨hs, sub hc⟩) (ask_le A (hX (s, c) ⟨hs, sub hc⟩) (hY (s, c) ⟨hs, sub hc⟩)) (norm_nonneg _) j0)
    (fun c hc => by
      have p : (s, c) ∈ Icc 0 T ×ˢ Icc c₀ c₁ := ⟨hs, sub hc⟩
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      refine add_le_add (mul_le_mul (hj' _ p) (ask_le A (hX _ p) (hY _ p)) (norm_nonneg _) j0') (mul_le_mul (hj _ p) ((norm_add_le _ _).trans ?_) (norm_nonneg _) j0)
      exact add_le_add (ask_le A (hX _ p) (hY' _ p)) (ask_le A (hX' _ p) (hY _ p)))
  have e : ∀ c, ⟪wave κ σ χ s c, A (wave κ τ η s c)⟫_ℂ = turn (κ * (τ s c - σ s c)) * (((τc s c - σc s c : ℝ) : ℂ) * ((((τc s c - σc s c)⁻¹ : ℝ) : ℂ) * ⟪χ s c, A (η s c)⟫_ℂ)) := fun c => by
    rw [Heavyroad.wave, Heavyroad.wave, cross, ← mul_assoc (((τc s c - σc s c : ℝ) : ℂ)), ← Complex.ofReal_mul, mul_inv_cancel₀ (ne' s c), Complex.ofReal_one, one_mul]
  simp only [e]
  refine t.trans (div_le_div_of_nonneg_right ?_ κ0.le)
  have w : (v - u) * (j' * (‖A‖ * (X * Y)) + j * (‖A‖ * (X * Y') + ‖A‖ * (X' * Y))) ≤ (c₁ - c₀) * (j' * (‖A‖ * (X * Y)) + j * (‖A‖ * (X * Y') + ‖A‖ * (X' * Y))) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  calc _ ≤ 2 * (j * (‖A‖ * (X * Y))) + (c₁ - c₀) * (j' * (‖A‖ * (X * Y)) + j * (‖A‖ * (X * Y') + ‖A‖ * (X' * Y))) := by linarith
    _ = _ := by ring

end apart
section answers

omit [NormedAddCommGroup W] [InnerProductSpace ℂ W] in
/-- A part of the rectangle does not give more than the whole. -/
theorem part_le {T c₀ c₁ s₀ s₁ u v : ℝ} {f : ℝ → ℝ → ℝ} (fc : Continuous fun p : ℝ × ℝ => f p.1 p.2) (f0 : ∀ s c, 0 ≤ f s c) (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s₁) (h2 : s₁ ≤ T) (k0 : c₀ ≤ u) (k1 : u ≤ v) (k2 : v ≤ c₁) :
    ∫ s in s₀..s₁, ∫ c in u..v, f s c ≤ ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, f s c := by
  have inn : ∀ a b, Continuous fun s => ∫ c in a..b, f s c := fun a b => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) fc _ _
  have ro : ∀ s, Continuous (f s) := fun s => by
    have := fc.comp (Continuous.prodMk_right s)
    exact this
  refine (intervalIntegral.integral_mono_on h1 ((inn u v).intervalIntegrable _ _) ((inn c₀ c₁).intervalIntegrable _ _) fun s _ => ?_).trans ?_
  · exact intervalIntegral.integral_mono_interval k0 k1 k2 (Filter.Eventually.of_forall fun c => f0 s c) ((ro s).intervalIntegrable _ _)
  · exact intervalIntegral.integral_mono_interval h0 h1 h2 (Filter.Eventually.of_forall fun s => intervalIntegral.integral_nonneg (k0.trans (k1.trans k2)) fun c _ => f0 s c) ((inn c₀ c₁).intervalIntegrable _ _)

/-- Two states that are close give answers that are close. -/
theorem ask_near (A : W →L[ℂ] W) {η : ℝ} (η0 : 0 < η) (η2 : η ≤ 2) (x y : W) : ‖⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ‖ ≤ ‖A‖ * (3 / η * ‖x - y‖ ^ 2 + η * ‖y‖ ^ 2) := by
  have e : ⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ = ⟪x - y, A (x - y)⟫_ℂ + ⟪x - y, A y⟫_ℂ + ⟪y, A (x - y)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  have a := ask_le A (le_refl ‖x - y‖) (le_refl ‖x - y‖)
  have b := ask_le A (le_refl ‖x - y‖) (le_refl ‖y‖)
  have c := ask_le A (le_refl ‖y‖) (le_refl ‖x - y‖)
  have s : 2 * (‖x - y‖ * ‖y‖) ≤ 1 / η * ‖x - y‖ ^ 2 + η * ‖y‖ ^ 2 := by
    have p : 0 ≤ 1 / η * (‖x - y‖ - η * ‖y‖) ^ 2 := by positivity
    have q : 1 / η * (‖x - y‖ - η * ‖y‖) ^ 2 = 1 / η * ‖x - y‖ ^ 2 - 2 * (‖x - y‖ * ‖y‖) + η * ‖y‖ ^ 2 := by
      field_simp
      ring
    linarith
  have o : ‖x - y‖ ^ 2 ≤ 2 / η * ‖x - y‖ ^ 2 := le_mul_of_one_le_left (by positivity) ((one_le_div η0).mpr η2)
  have t : 3 / η * ‖x - y‖ ^ 2 = 2 / η * ‖x - y‖ ^ 2 + 1 / η * ‖x - y‖ ^ 2 := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  calc _ ≤ ‖A‖ * (‖x - y‖ * ‖x - y‖) + ‖A‖ * (‖x - y‖ * ‖y‖) + ‖A‖ * (‖y‖ * ‖x - y‖) := add_le_add (add_le_add a b) c
    _ = ‖A‖ * (‖x - y‖ ^ 2 + 2 * (‖x - y‖ * ‖y‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

variable [CompleteSpace W] {ι : Type*} [Fintype ι] {T c₀ c₁ δ : ℝ} {e e' : ℝ → ℝ → ℝ} {h h' : ℝ → ℝ → W →L[ℂ] W}
  {σ σs σc σsc σcc : ι → ℝ → ℝ → ℝ} {χ χs χc χsc : ι → ℝ → ℝ → W}

omit [CompleteSpace W] in
/-- **The stories of a family do not disturb each other.** For any question `A` about the content and any ranges of the two sizes, the sum of the waves gives the sum of the answers of the single stories, up to `C ‖A‖ / κ`. -/
theorem no_mixing (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (g : Family e h T c₀ c₁ σ σs σc σsc σcc χ χs χc χsc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ, 0 < κ → ∀ A : W →L[ℂ] W, ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
      ‖(∫ s in s₀..s₁, ∫ c in u..v, ⟪∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c, A (∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c)⟫_ℂ) -
        ∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪hold T c₀ c₁ (χ i) s c, A (hold T c₀ c₁ (χ i) s c)⟫_ℂ‖ ≤ C * ‖A‖ / κ := by
  classical
  have p := fun i => plain_held (g.ride i) T0 c01
  have r := fun i => (g.ride i).held T0 c01
  have io := @Ioo_subset_Icc_self ℝ _ 0 T
  have io' := @Ioo_subset_Icc_self ℝ _ c₀ c₁
  have two : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ (i ≠ j → ∀ κ, 0 < κ → ∀ A : W →L[ℂ] W, ∀ s ∈ Icc 0 T, ∀ u v, c₀ ≤ u → u ≤ v → v ≤ c₁ →
      ‖∫ c in u..v, ⟪wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c, A (wave κ (hold T c₀ c₁ (σ j)) (hold T c₀ c₁ (χ j)) s c)⟫_ℂ‖ ≤ C * ‖A‖ / κ) := fun i j => by
    rcases eq_or_ne i j with q | q
    · exact ⟨0, le_rfl, fun n => absurd q n⟩
    · have cc : ∀ i, ∀ s ∈ Icc 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (hold T c₀ c₁ (σc i) s) (hold T c₀ c₁ (σcc i) s c) c := fun i s hs c hc => by
        rw [hold_eq hs (io' hc)]
        exact hold_c hs hc (g.σ_cc i s hs c hc)
      obtain ⟨C, C0, h⟩ := apart (σ := hold T c₀ c₁ (σ i)) (τ := hold T c₀ c₁ (σ j)) (σcc := hold T c₀ c₁ (σcc i)) (τcc := hold T c₀ c₁ (σcc j)) T0 c01 (p i).a (p i).a₂ (hold_cont T0 c01 (g.c_σcc i)) (p j).a (p j).a₂ (hold_cont T0 c01 (g.c_σcc j))
        (p i).b (p i).b₂ (p j).b (p j).b₂ (r i).σ_c (cc i) (r j).σ_c (cc j) (r i).χ_c (r j).χ_c
        fun s c => g.differ i j q _ ⟨le_max_left _ _, max_le T0 (min_le_left _ _)⟩ _ ⟨le_max_left _ _, max_le c01 (min_le_left _ _)⟩
      exact ⟨C, C0, fun _ => h⟩
  choose C C0 hC using two
  refine ⟨∑ i, ∑ j, T * C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg T0 (C0 i j), fun κ κ0 A s₀ s₁ u v h0 h1 h2 k0 k1 k2 => ?_⟩
  let w : ι → ℝ → ℝ → W := fun i => wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i))
  let x : ι → ℝ → ℝ → W := fun i => hold T c₀ c₁ (χ i)
  let m : ι → ι → ℝ → ℝ → ℂ := fun i j s c => if i = j then 0 else ⟪w i s c, A (w j s c)⟫_ℂ
  have wc : ∀ i, Continuous fun p : ℝ × ℝ => w i p.1 p.2 := fun i => (p i).wave κ
  have xc : ∀ i, Continuous fun p : ℝ × ℝ => ⟪x i p.1 p.2, A (x i p.1 p.2)⟫_ℂ := fun i => (p i).b.inner (𝕜 := ℂ) (A.continuous.comp (p i).b)
  have mc : ∀ i j, Continuous fun p : ℝ × ℝ => m i j p.1 p.2 := fun i j => by
    by_cases q : i = j
    · simp only [m, if_pos q]
      exact continuous_const
    · simp only [m, if_neg q]
      exact (wc i).inner (𝕜 := ℂ) (A.continuous.comp (wc j))
  have ro : ∀ {f : ℝ → ℝ → ℂ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ s, Continuous (f s) := fun hf s => by
    have := hf.comp (Continuous.prodMk_right s)
    exact this
  have inn : ∀ {f : ℝ → ℝ → ℂ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → Continuous fun s => ∫ c in u..v, f s c := fun {f} hf => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf _ _
  have pt : ∀ s c, ⟪∑ i, w i s c, A (∑ i, w i s c)⟫_ℂ = (∑ i, ⟪x i s c, A (x i s c)⟫_ℂ) + ∑ i, ∑ j, m i j s c := fun s c => by
    rw [map_sum, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (a := i) _ (fun j => m i j s c) (Finset.mem_univ i)]
    have d : ⟪w i s c, A (w i s c)⟫_ℂ = ⟪x i s c, A (x i s c)⟫_ℂ := by
      show ⟪turn (κ * _) • _, A (turn (κ * _) • _)⟫_ℂ = _
      rw [cross, sub_self, mul_zero, show turn 0 = 1 by simp [turn], one_mul]
    rw [d, show m i i s c = 0 from if_pos rfl, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    exact (if_neg (Finset.ne_of_mem_erase hj).symm).symm
  have x1 : ∀ i s, Continuous fun c => ⟪x i s c, A (x i s c)⟫_ℂ := fun i s => by
    have := (xc i).comp (Continuous.prodMk_right s)
    exact this
  have m1 : ∀ i j s, Continuous fun c => m i j s c := fun i j s => by
    have := (mc i j).comp (Continuous.prodMk_right s)
    exact this
  have x2 : ∀ i, Continuous fun s => ∫ c in u..v, ⟪x i s c, A (x i s c)⟫_ℂ := fun i => inn (f := fun s c => ⟪x i s c, A (x i s c)⟫_ℂ) (xc i)
  have m2 : ∀ i j, Continuous fun s => ∫ c in u..v, m i j s c := fun i j => inn (mc i j)
  have row1 : ∀ s, ∫ c in u..v, ⟪∑ i, w i s c, A (∑ i, w i s c)⟫_ℂ = (∑ i, ∫ c in u..v, ⟪x i s c, A (x i s c)⟫_ℂ) + ∑ i, ∑ j, ∫ c in u..v, m i j s c := fun s => by
    simp only [pt]
    rw [intervalIntegral.integral_add ((continuous_finset_sum _ fun i _ => x1 i s).intervalIntegrable _ _) ((continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => m1 i j s).intervalIntegrable _ _),
      intervalIntegral.integral_finset_sum fun i _ => (x1 i s).intervalIntegrable _ _, intervalIntegral.integral_finset_sum fun i _ => (continuous_finset_sum _ fun j _ => m1 i j s).intervalIntegrable _ _]
    congr 1
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finset_sum fun j _ => (m1 i j s).intervalIntegrable _ _
  have all : ∫ s in s₀..s₁, ∫ c in u..v, ⟪∑ i, w i s c, A (∑ i, w i s c)⟫_ℂ = (∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪x i s c, A (x i s c)⟫_ℂ) + ∑ i, ∑ j, ∫ s in s₀..s₁, ∫ c in u..v, m i j s c := by
    simp only [row1]
    rw [intervalIntegral.integral_add ((continuous_finset_sum _ fun i _ => x2 i).intervalIntegrable _ _) ((continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => m2 i j).intervalIntegrable _ _),
      intervalIntegral.integral_finset_sum fun i _ => (x2 i).intervalIntegrable _ _, intervalIntegral.integral_finset_sum fun i _ => (continuous_finset_sum _ fun j _ => m2 i j).intervalIntegrable _ _]
    congr 1
    exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finset_sum fun j _ => (m2 i j).intervalIntegrable _ _
  rw [show (∫ s in s₀..s₁, ∫ c in u..v, ⟪∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c, A (∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c)⟫_ℂ) = _ from all, add_sub_cancel_left]
  rw [Finset.sum_mul, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have b0 : 0 ≤ C i j * ‖A‖ / κ := by have := C0 i j; positivity
  have each : ∀ s ∈ Icc 0 T, ‖∫ c in u..v, m i j s c‖ ≤ C i j * ‖A‖ / κ := fun s hs => by
    by_cases q : i = j
    · simp only [m, if_pos q, intervalIntegral.integral_zero, norm_zero]
      exact b0
    · simp only [m, if_neg q]
      exact hC i j q κ κ0 A s hs u v k0 k1 k2
  calc _ ≤ ∫ s in s₀..s₁, ‖∫ c in u..v, m i j s c‖ := intervalIntegral.norm_integral_le_integral_norm h1
    _ ≤ ∫ _ in s₀..s₁, C i j * ‖A‖ / κ := intervalIntegral.integral_mono_on h1 ((inn (mc i j)).norm.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun s hs => each s ⟨h0.trans hs.1, hs.2.trans h2⟩
    _ = (s₁ - s₀) * (C i j * ‖A‖ / κ) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ T * (C i j * ‖A‖ / κ) := mul_le_mul_of_nonneg_right (by linarith) b0
    _ = _ := by ring

/-- **Every question about the content is answered as in a mixture of black holes.** On the two near edges let the state be a sum of quick waves with different momenta and with amplitudes that change slowly, up to an error `ε ≤ 1`. Ask any question `A` about the content, together with any ranges `s₀ … s₁` and `u … v` of the two sizes of space. The answer is the sum of the answers in the single stories `χ i`, up to `C ‖A‖ (ε + 1 / κ)`. In each story the content follows Schrödinger's equation. `C` depends on the stories and on the energy, and not on `κ`, `ε`, the solution `Ψ`, the question or the ranges. -/
theorem answers (T0 : 0 < T) (c01 : c₀ ≤ c₁) (δ0 : 0 < δ) (f : Filling e e' h h' T c₀ c₁ δ) (g : Family e h T c₀ c₁ σ σs σc σsc σcc χ χs χc χsc) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      ∫ s in (0 : ℝ)..T, ‖Ψ s c₀ - ∑ i, wave κ (σ i) (χ i) s c₀‖ ^ 2 ≤ ε ^ 2 → ∫ c in c₀..c₁, ‖G 0 c - ∑ i, waveC κ (σ i) (σc i) (χ i) (χc i) 0 c‖ ^ 2 ≤ κ ^ 2 * ε ^ 2 →
      ∀ A : W →L[ℂ] W, ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
        ‖(∫ s in s₀..s₁, ∫ c in u..v, ⟪Ψ s c, A (Ψ s c)⟫_ℂ) - ∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪χ i s c, A (χ i s c)⟫_ℂ‖ ≤ C * ‖A‖ * (ε + 1 / κ) := by
  obtain ⟨C, κ₀, C0, κ01, near⟩ := mixture T0 c01 δ0 f g.ride
  obtain ⟨D, D0, mix⟩ := no_mixing T0.le c01 g
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  choose B hB using fun i => k.exists_bound_of_continuousOn (g.ride i).c_χ
  have p := fun i => plain_held (g.ride i) T0.le c01
  have d0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  refine ⟨3 * C + T * ((c₁ - c₀) * (∑ i, B i) ^ 2) + D, κ₀, by positivity, κ01, fun κ hκ Ψ G so ε ε0 ε1 edge start A s₀ s₁ u v h0 h1 h2 k0 k1 k2 => ?_⟩
  have κ1 : 1 ≤ κ := κ01.trans hκ
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have i0 : 0 < 1 / κ := by positivity
  have i1 : 1 / κ ≤ 1 := (div_le_one κ0).mpr κ1
  obtain ⟨η, hη⟩ : ∃ η, η = ε + 1 / κ := ⟨_, rfl⟩
  have η0 : 0 < η := by linarith
  have η2 : η ≤ 2 := by linarith
  let S : ℝ → ℝ → W := fun s c => ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c
  have Sc : Continuous fun p : ℝ × ℝ => S p.1 p.2 := continuous_finset_sum _ fun i _ => (p i).wave κ
  have Sb : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖S s c‖ ≤ ∑ i, B i := fun s hs c hc => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [wave_held κ hs hc, Heavyroad.wave, norm_smul, turn_norm, one_mul]
    exact hB i (s, c) ⟨hs, hc⟩)
  have q : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - S s c‖ ^ 2 ≤ C * η ^ 2 := by
    refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_)) ((near κ hκ Ψ G so ε edge start).trans (mul_le_mul_of_nonneg_left ?_ C0))
    · rw [uIcc_of_le T0.le] at hs
      rw [uIcc_of_le c01] at hc
      simp only [S]
      rw [Finset.sum_congr rfl fun i _ => wave_held κ hs hc]
    · have e : (1 / κ) ^ 2 = 1 / κ ^ 2 := by rw [div_pow, one_pow]
      rw [hη, ← e]
      nlinarith [mul_nonneg ε0 i0.le]
  have pc : Continuous fun p : ℝ × ℝ => ⟪Ψ p.1 p.2, A (Ψ p.1 p.2)⟫_ℂ := so.whole.inner (𝕜 := ℂ) (A.continuous.comp so.whole)
  have sc : Continuous fun p : ℝ × ℝ => ⟪S p.1 p.2, A (S p.1 p.2)⟫_ℂ := Sc.inner (𝕜 := ℂ) (A.continuous.comp Sc)
  have ro : ∀ {f : ℝ → ℝ → ℂ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ s, Continuous (f s) := fun hf s => by
    have := hf.comp (Continuous.prodMk_right s)
    exact this
  have inn : ∀ {f : ℝ → ℝ → ℂ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ a b, Continuous fun s => ∫ c in a..b, f s c := fun {f} hf a b => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf _ _
  have innr : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ a b, Continuous fun s => ∫ c in a..b, f s c := fun {f} hf a b => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf _ _
  have D2 : Continuous fun p : ℝ × ℝ => ‖Ψ p.1 p.2 - S p.1 p.2‖ ^ 2 := (so.whole.sub Sc).norm.pow 2
  have S2 : Continuous fun p : ℝ × ℝ => ‖S p.1 p.2‖ ^ 2 := Sc.norm.pow 2
  have dc : Continuous fun p : ℝ × ℝ => ⟪Ψ p.1 p.2, A (Ψ p.1 p.2)⟫_ℂ - ⟪S p.1 p.2, A (S p.1 p.2)⟫_ℂ := pc.sub sc
  have rc : Continuous fun p : ℝ × ℝ => ‖A‖ * (3 / η * ‖Ψ p.1 p.2 - S p.1 p.2‖ ^ 2 + η * ‖S p.1 p.2‖ ^ 2) := continuous_const.mul ((continuous_const.mul D2).add (continuous_const.mul S2))
  have first : ‖∫ s in s₀..s₁, ∫ c in u..v, (⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ)‖ ≤ ‖A‖ * (3 * C + T * ((c₁ - c₀) * (∑ i, B i) ^ 2)) * η := by
    have i2 := inn (f := fun s c => ⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ) dc u v
    have i3 := innr (f := fun s c => ‖A‖ * (3 / η * ‖Ψ s c - S s c‖ ^ 2 + η * ‖S s c‖ ^ 2)) rc u v
    have a1 : ‖∫ s in s₀..s₁, ∫ c in u..v, (⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ)‖ ≤ ∫ s in s₀..s₁, ∫ c in u..v, ‖A‖ * (3 / η * ‖Ψ s c - S s c‖ ^ 2 + η * ‖S s c‖ ^ 2) := by
      refine (intervalIntegral.norm_integral_le_integral_norm h1).trans (intervalIntegral.integral_mono_on h1 (i2.norm.intervalIntegrable _ _) (i3.intervalIntegrable _ _) fun s _ => ?_)
      have j2 := ro (f := fun s c => ⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ) dc s
      have j3 : Continuous fun c => ‖A‖ * (3 / η * ‖Ψ s c - S s c‖ ^ 2 + η * ‖S s c‖ ^ 2) := by
        have := rc.comp (Continuous.prodMk_right s)
        exact this
      exact (intervalIntegral.norm_integral_le_integral_norm k1).trans (intervalIntegral.integral_mono_on k1 (j2.norm.intervalIntegrable _ _) (j3.intervalIntegrable _ _) fun c _ => ask_near A η0 η2 _ _)
    refine a1.trans ((part_le (f := fun s c => ‖A‖ * (3 / η * ‖Ψ s c - S s c‖ ^ 2 + η * ‖S s c‖ ^ 2)) rc (fun s c => by positivity) h0 h1 h2 k0 k1 k2).trans ?_)
    have r1 : ∀ s, Continuous fun c => ‖Ψ s c - S s c‖ ^ 2 := fun s => by
      have := D2.comp (Continuous.prodMk_right s)
      exact this
    have r2 : ∀ s, Continuous fun c => ‖S s c‖ ^ 2 := fun s => by
      have := S2.comp (Continuous.prodMk_right s)
      exact this
    have o1 := innr (f := fun s c => ‖Ψ s c - S s c‖ ^ 2) D2 c₀ c₁
    have o2 := innr (f := fun s c => ‖S s c‖ ^ 2) S2 c₀ c₁
    have e : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖A‖ * (3 / η * ‖Ψ s c - S s c‖ ^ 2 + η * ‖S s c‖ ^ 2) = ‖A‖ * (3 / η * (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - S s c‖ ^ 2) + η * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖S s c‖ ^ 2) := by
      have l : ∀ s, ∫ c in c₀..c₁, ‖A‖ * (3 / η * ‖Ψ s c - S s c‖ ^ 2 + η * ‖S s c‖ ^ 2) = ‖A‖ * (3 / η * (∫ c in c₀..c₁, ‖Ψ s c - S s c‖ ^ 2) + η * ∫ c in c₀..c₁, ‖S s c‖ ^ 2) := fun s => by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((continuous_const.mul (r1 s)).intervalIntegrable _ _) ((continuous_const.mul (r2 s)).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [l]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((continuous_const.mul o1).intervalIntegrable _ _) ((continuous_const.mul o2).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have b : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖S s c‖ ^ 2 ≤ T * ((c₁ - c₀) * (∑ i, B i) ^ 2) := by
      refine (intervalIntegral.integral_mono_on T0.le (o2.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun s hs => ?_).trans (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
      refine (intervalIntegral.integral_mono_on c01 ((r2 s).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun c hc => pow_le_pow_left₀ (norm_nonneg _) (Sb s hs c hc) 2).trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [e]
    calc _ ≤ ‖A‖ * (3 / η * (C * η ^ 2) + η * (T * ((c₁ - c₀) * (∑ i, B i) ^ 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left q (by positivity)) (mul_le_mul_of_nonneg_left b η0.le)) (norm_nonneg _)
      _ = _ := by field_simp
  have second := mix κ κ0 A s₀ s₁ u v h0 h1 h2 k0 k1 k2
  have split : ∫ s in s₀..s₁, ∫ c in u..v, (⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ) = (∫ s in s₀..s₁, ∫ c in u..v, ⟪Ψ s c, A (Ψ s c)⟫_ℂ) - ∫ s in s₀..s₁, ∫ c in u..v, ⟪S s c, A (S s c)⟫_ℂ := by
    have l : ∀ s, ∫ c in u..v, (⟪Ψ s c, A (Ψ s c)⟫_ℂ - ⟪S s c, A (S s c)⟫_ℂ) = (∫ c in u..v, ⟪Ψ s c, A (Ψ s c)⟫_ℂ) - ∫ c in u..v, ⟪S s c, A (S s c)⟫_ℂ := fun s =>
      intervalIntegral.integral_sub ((ro (f := fun s c => ⟪Ψ s c, A (Ψ s c)⟫_ℂ) pc s).intervalIntegrable _ _) ((ro (f := fun s c => ⟪S s c, A (S s c)⟫_ℂ) sc s).intervalIntegrable _ _)
    simp only [l]
    exact intervalIntegral.integral_sub ((inn (f := fun s c => ⟪Ψ s c, A (Ψ s c)⟫_ℂ) pc u v).intervalIntegrable _ _) ((inn (f := fun s c => ⟪S s c, A (S s c)⟫_ℂ) sc u v).intervalIntegrable _ _)
  have un : ∀ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪hold T c₀ c₁ (χ i) s c, A (hold T c₀ c₁ (χ i) s c)⟫_ℂ = ∫ s in s₀..s₁, ∫ c in u..v, ⟪χ i s c, A (χ i s c)⟫_ℂ := fun i => by
    refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le h1] at hs
    rw [uIcc_of_le k1] at hc
    simp only [hold_eq (f := χ i) (Icc_subset_Icc h0 h2 hs) (Icc_subset_Icc k0 k2 hc)]
  simp only [un] at second
  rw [split] at first
  have tri : ∀ x y z : ℂ, ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := fun x y z => by
    have := norm_add_le (x - y) (y - z)
    rwa [sub_add_sub_cancel] at this
  refine (tri _ _ _).trans ((add_le_add first second).trans ?_)
  have last : D * ‖A‖ / κ ≤ D * ‖A‖ * η := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg D0 (norm_nonneg _))
  rw [← hη]
  calc _ ≤ ‖A‖ * (3 * C + T * ((c₁ - c₀) * (∑ i, B i) ^ 2)) * η + D * ‖A‖ * η := add_le_add_left last _
    _ = _ := by ring

omit [Fintype ι] [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- A continuous square with the integral zero on the rectangle is zero there. -/
theorem nothing_left (T0 : 0 < T) (c01 : c₀ < c₁) {d : ℝ → ℝ → W} (dc : Continuous fun p : ℝ × ℝ => d p.1 p.2) (z : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖d s c‖ ^ 2 ≤ 0) :
    ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, d s c = 0 := by
  intro s hs c hc
  by_contra ne
  have q : Continuous fun p : ℝ × ℝ => ‖d p.1 p.2‖ ^ 2 := dc.norm.pow 2
  have inn : Continuous fun s => ∫ c in c₀..c₁, ‖d s c‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖d s c‖ ^ 2) q _ _
  have ro : Continuous fun c => ‖d s c‖ ^ 2 := by
    have := q.comp (Continuous.prodMk_right s)
    exact this
  have a : 0 < ∫ c in c₀..c₁, ‖d s c‖ ^ 2 := intervalIntegral.integral_pos c01 ro.continuousOn (fun _ _ => by positivity) ⟨c, hc, by have := norm_pos_iff.mpr ne; positivity⟩
  have b := intervalIntegral.integral_pos T0 inn.continuousOn (fun s _ => intervalIntegral.integral_nonneg c01.le fun _ _ => by positivity) ⟨s, hs, a⟩
  exact absurd z (not_le.mpr b)

omit [CompleteSpace W] in
/-- The difference of two stories along the same paths is a story. -/
theorem Ride.sub {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc η ηs ηc ηsc : ℝ → ℝ → W} (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (o' : Ride e h T c₀ c₁ σ σs σc σsc η ηs ηc ηsc) :
    Ride e h T c₀ c₁ σ σs σc σsc (fun s c => χ s c - η s c) (fun s c => χs s c - ηs s c) (fun s c => χc s c - ηc s c) (fun s c => χsc s c - ηsc s c) where
  c_σ := o.c_σ
  c_σs := o.c_σs
  c_σc := o.c_σc
  c_σsc := o.c_σsc
  c_χ := o.c_χ.sub o'.c_χ
  c_χs := o.c_χs.sub o'.c_χs
  c_χc := o.c_χc.sub o'.c_χc
  c_χsc := o.c_χsc.sub o'.c_χsc
  σ_s := o.σ_s
  σ_c := o.σ_c
  σ_sc := o.σ_sc
  χ_s := fun s hs c hc => (o.χ_s s hs c hc).sub (o'.χ_s s hs c hc)
  χ_c := fun s hs c hc => (o.χ_c s hs c hc).sub (o'.χ_c s hs c hc)
  χ_sc := fun s hs c hc => (o.χ_sc s hs c hc).sub (o'.χ_sc s hs c hc)
  road := o.road
  law := fun s hs c hc => by
    have a := o.law s hs c hc
    have b := o'.law s hs c hc
    calc _ = (σc s c • χs s c + σs s c • χc s c + σsc s c • χ s c) - (σc s c • ηs s c + σs s c • ηc s c + σsc s c • η s c) := by module
      _ = _ := by
        rw [a, b, map_sub]
        module

omit [CompleteSpace W] in
/-- **For given momenta the states fix their stories, for large `κ`.** Two families with the same momenta are given. For arbitrarily large `κ` there are states that are close to the sum of the waves of both families. Then the stories of the two families are the same. So one state cannot hold two different stories for the same momenta. -/
theorem only_these (T0 : 0 < T) (c01 : c₀ < c₁) {η ηs ηc ηsc : ι → ℝ → ℝ → W} (g : Family e h T c₀ c₁ σ σs σc σsc σcc χ χs χc χsc) (g' : Family e h T c₀ c₁ σ σs σc σsc σcc η ηs ηc ηsc)
    (both : ∀ ε, 0 < ε → ∀ K : ℝ, ∃ κ, K ≤ κ ∧ 0 < κ ∧ ∃ Ψ : ℝ → ℝ → W, (Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) ∧
      ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - ∑ i, wave κ (σ i) (χ i) s c‖ ^ 2 ≤ ε ∧ ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - ∑ i, wave κ (σ i) (η i) s c‖ ^ 2 ≤ ε) :
    ∀ i, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, χ i s c = η i s c := by
  let d : ι → ℝ → ℝ → W := fun i s c => χ i s c - η i s c
  have gd : Family e h T c₀ c₁ σ σs σc σsc σcc d _ _ _ := ⟨fun i => Ride.sub (g.ride i) (g'.ride i), g.c_σcc, g.σ_cc, g.differ⟩
  obtain ⟨C, C0, mix⟩ := no_mixing T0.le c01.le gd
  have p := fun i => plain_held (g.ride i) T0.le c01.le
  have p' := fun i => plain_held (g'.ride i) T0.le c01.le
  have pd := fun i => plain_held (gd.ride i) T0.le c01.le
  let u : ι → ℝ → ℝ → W := fun i => hold T c₀ c₁ (d i)
  have uc : ∀ i, Continuous fun p : ℝ × ℝ => ‖u i p.1 p.2‖ ^ 2 := fun i => (pd i).b.norm.pow 2
  have total0 : ∑ i, ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖u i s c‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε ε0 => ?_
    rw [zero_add]
    obtain ⟨κ, hK, κ0, Ψ, Ψc, n1, n2⟩ := both (ε / 5) (by positivity) (5 * (C * ‖(1 : W →L[ℂ] W)‖) / ε)
    have m := mix κ κ0 1 0 T c₀ c₁ le_rfl T0.le le_rfl le_rfl c01.le le_rfl
    have sq : ∀ x : W, ⟪x, (1 : W →L[ℂ] W) x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      show ⟪x, x⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    simp only [sq, intervalIntegral.integral_ofReal] at m
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real] at m
    have low := (abs_le.mp m).1
    let S : ℝ → ℝ → W := fun s c => ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) s c
    let S' : ℝ → ℝ → W := fun s c => ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (η i)) s c
    have Sc : Continuous fun p : ℝ × ℝ => S p.1 p.2 := continuous_finset_sum _ fun i _ => (p i).wave κ
    have Sc' : Continuous fun p : ℝ × ℝ => S' p.1 p.2 := continuous_finset_sum _ fun i _ => (p' i).wave κ
    have a1 : Continuous fun p : ℝ × ℝ => ‖Ψ p.1 p.2 - S p.1 p.2‖ ^ 2 := (Ψc.sub Sc).norm.pow 2
    have a2 : Continuous fun p : ℝ × ℝ => ‖Ψ p.1 p.2 - S' p.1 p.2‖ ^ 2 := (Ψc.sub Sc').norm.pow 2
    have innr : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → Continuous fun s => ∫ c in c₀..c₁, f s c := fun {f} hf => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf _ _
    have ro : ∀ {f : ℝ → ℝ → ℝ}, (Continuous fun p : ℝ × ℝ => f p.1 p.2) → ∀ s, Continuous (f s) := fun hf s => by
      have := hf.comp (Continuous.prodMk_right s)
      exact this
    have b1 := ro (f := fun s c => ‖Ψ s c - S s c‖ ^ 2) a1
    have b2 := ro (f := fun s c => ‖Ψ s c - S' s c‖ ^ 2) a2
    have o1 := innr (f := fun s c => ‖Ψ s c - S s c‖ ^ 2) a1
    have o2 := innr (f := fun s c => ‖Ψ s c - S' s c‖ ^ 2) a2
    have wd : Continuous fun p : ℝ × ℝ => ‖∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (d i)) p.1 p.2‖ ^ 2 := (continuous_finset_sum _ fun i _ => (pd i).wave κ).norm.pow 2
    have eq : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (d i)) s c = S s c - S' s c := fun s hs c hc => by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Heavyroad.wave, hold_eq hs hc, d, smul_sub]
    have n1' : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - S s c‖ ^ 2 ≤ ε / 5 := by
      refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_)) n1
      rw [uIcc_of_le T0.le] at hs
      rw [uIcc_of_le c01.le] at hc
      simp only [S]
      rw [Finset.sum_congr rfl fun i _ => wave_held κ hs hc]
    have n2' : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - S' s c‖ ^ 2 ≤ ε / 5 := by
      refine le_trans (le_of_eq (intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_)) n2
      rw [uIcc_of_le T0.le] at hs
      rw [uIcc_of_le c01.le] at hc
      simp only [S']
      rw [Finset.sum_congr rfl fun i _ => wave_held κ hs hc]
    have up : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (d i)) s c‖ ^ 2 ≤ 4 * (ε / 5) := by
      have l : ∀ s, ∫ c in c₀..c₁, (2 * ‖Ψ s c - S s c‖ ^ 2 + 2 * ‖Ψ s c - S' s c‖ ^ 2) = 2 * (∫ c in c₀..c₁, ‖Ψ s c - S s c‖ ^ 2) + 2 * ∫ c in c₀..c₁, ‖Ψ s c - S' s c‖ ^ 2 := fun s => by
        rw [intervalIntegral.integral_add ((continuous_const.mul (b1 s)).intervalIntegrable _ _) ((continuous_const.mul (b2 s)).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have r : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (d i)) s c‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, (2 * (∫ c in c₀..c₁, ‖Ψ s c - S s c‖ ^ 2) + 2 * ∫ c in c₀..c₁, ‖Ψ s c - S' s c‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on T0.le ((innr (f := fun s c => ‖∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (d i)) s c‖ ^ 2) wd).intervalIntegrable _ _) (((continuous_const.mul o1).add (continuous_const.mul o2)).intervalIntegrable _ _) fun s hs => ?_
        rw [← l]
        refine intervalIntegral.integral_mono_on c01.le ((ro (f := fun s c => ‖∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (d i)) s c‖ ^ 2) wd s).intervalIntegrable _ _) (((continuous_const.mul (b1 s)).add (continuous_const.mul (b2 s))).intervalIntegrable _ _) fun c hc => ?_
        rw [eq s hs c hc, show S s c - S' s c = (Ψ s c - S' s c) - (Ψ s c - S s c) by abel]
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Ψ s c - S' s c) (Ψ s c - S s c)) 2
        nlinarith [sq_nonneg (‖Ψ s c - S' s c‖ - ‖Ψ s c - S s c‖)]
      refine r.trans ?_
      rw [intervalIntegral.integral_add ((continuous_const.mul o1).intervalIntegrable _ _) ((continuous_const.mul o2).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    have sm : C * ‖(1 : W →L[ℂ] W)‖ / κ ≤ ε / 5 := by
      rw [div_le_iff₀ ε0] at hK
      rw [div_le_iff₀ κ0]
      linarith
    linarith
  intro i s hs c hc
  have each : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖u i s c‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun i => ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖u i s c‖ ^ 2) (fun i _ => intervalIntegral.integral_nonneg T0.le fun _ _ => intervalIntegral.integral_nonneg c01.le fun _ _ => by positivity) (Finset.mem_univ i)).trans total0
  have z := nothing_left T0 c01 (d := u i) (pd i).b each s hs c hc
  rw [show u i s c = d i s c from hold_eq hs hc] at z
  exact sub_eq_zero.mp z

/-- **Exact values on the edges.** The state is the sum of the waves on the two near edges. Then it is this sum on the whole rectangle up to an error with the mean square `C / κ ^ 2`, and every question about the content is answered as in a mixture of the stories, up to `C ‖A‖ / κ`. -/
theorem exact_edges (T0 : 0 < T) (c01 : c₀ ≤ c₁) (δ0 : 0 < δ) (f : Filling e e' h h' T c₀ c₁ δ) (g : Family e h T c₀ c₁ σ σs σc σsc σcc χ χs χc χsc) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G →
      (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, wave κ (σ i) (χ i) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, wave κ (σ i) (χ i) 0 c) →
      (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - ∑ i, wave κ (σ i) (χ i) s c‖ ^ 2 ≤ C / κ ^ 2) ∧
      ∀ A : W →L[ℂ] W, ∀ s₀ s₁ u v, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ T → c₀ ≤ u → u ≤ v → v ≤ c₁ →
        ‖(∫ s in s₀..s₁, ∫ c in u..v, ⟪Ψ s c, A (Ψ s c)⟫_ℂ) - ∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪χ i s c, A (χ i s c)⟫_ℂ‖ ≤ C * ‖A‖ / κ := by
  obtain ⟨C, K, C0, K1, h1⟩ := mixture T0 c01 δ0 f g.ride
  obtain ⟨D, L, D0, L1, h2⟩ := answers T0 c01 δ0 f g
  refine ⟨C + D, max K L, add_nonneg C0 D0, K1.trans (le_max_left _ _), fun κ hκ Ψ G so e1 e2 => ?_⟩
  have κ0 : 0 < κ := one_pos.trans_le (K1.trans ((le_max_left _ _).trans hκ))
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have a : ∫ s in (0 : ℝ)..T, ‖Ψ s c₀ - ∑ i, wave κ (σ i) (χ i) s c₀‖ ^ 2 ≤ (0 : ℝ) ^ 2 := by
    refine le_of_eq ((intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans (by simp))
    rw [uIcc_of_le T0.le] at hs
    simp only [e1 s hs, sub_self, norm_zero]
    norm_num
  have b : ∫ c in c₀..c₁, ‖G 0 c - ∑ i, waveC κ (σ i) (σc i) (χ i) (χc i) 0 c‖ ^ 2 ≤ κ ^ 2 * (0 : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_of_le c01, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioo fun c hc => ?_]
    · simp
    · have d1 := so.along 0 l₀ c hc
      have d2 : HasDerivAt (Ψ 0) (∑ i, waveC κ (σ i) (σc i) (χ i) (χc i) 0 c) c := by
        refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => wave_c (κ := κ) (g.ride i) l₀ hc).congr_of_eventuallyEq ?_
        exact Filter.mem_of_superset (Ioo_mem_nhds hc.1 hc.2) fun x hx => e2 x (Ioo_subset_Icc_self hx)
      simp only [d1.unique d2, sub_self, norm_zero]
      norm_num
  have i0 : 0 ≤ 1 / κ := by positivity
  refine ⟨(h1 κ ((le_max_left _ _).trans hκ) Ψ G so 0 a b).trans ?_, fun A s₀ s₁ u v p0 p1 p2 k0 k1 k2 => (h2 κ ((le_max_right _ _).trans hκ) Ψ G so 0 le_rfl zero_le_one a b A s₀ s₁ u v p0 p1 p2 k0 k1 k2).trans ?_⟩
  · rw [zero_pow two_ne_zero, zero_add, mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [zero_add, mul_one_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) κ0.le

/-- Such states exist for every `κ`, here with the values on both edges. -/
theorem there_are (T0 : 0 ≤ T) (c01 : c₀ ≤ c₁) (f : Filling e e' h h' T c₀ c₁ δ) (o : ∀ i, Ride e h T c₀ c₁ (σ i) (σs i) (σc i) (σsc i) (χ i) (χs i) (χc i) (χsc i)) (κ : ℝ) :
    ∃ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G ∧ (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, wave κ (σ i) (χ i) s c₀) ∧ ∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, wave κ (σ i) (χ i) 0 c := by
  obtain ⟨Ψ, G, so, e1, e2⟩ := there_is T0 c01 f o κ
  refine ⟨Ψ, G, so, e1, fun c hc => ?_⟩
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0
  have p := fun i => plain_held (o i) T0 c01
  have sub' : Ioo c₀ c ⊆ Ioo c₀ c₁ := Ioo_subset_Ioo_right hc.2
  have Sc : Continuous fun p : ℝ × ℝ => ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) p.1 p.2 := continuous_finset_sum _ fun i _ => (p i).wave κ
  have Dc : Continuous fun x => Ψ 0 x - ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) 0 x := by
    have := (so.whole.sub Sc).comp (Continuous.prodMk_right (0 : ℝ))
    exact this
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => (0 : W)) hc.1 Dc.continuousOn (fun x hx => by
    have d := (so.along 0 l₀ x (sub' hx)).sub (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => wave_c (κ := κ) ((o i).held T0 c01) l₀ (sub' hx))
    refine d.congr_deriv ?_
    rw [e2 x (Ioo_subset_Icc_self (sub' hx)), sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => (waveC_held κ l₀ (Ioo_subset_Icc_self (sub' hx))).symm) (continuous_const.intervalIntegrable _ _)
  have r : ∀ c ∈ Icc c₀ c₁, ∑ i, wave κ (hold T c₀ c₁ (σ i)) (hold T c₀ c₁ (χ i)) 0 c = ∑ i, wave κ (σ i) (χ i) 0 c := fun c hc => Finset.sum_congr rfl fun i _ => wave_held κ l₀ hc
  rw [intervalIntegral.integral_zero, r c hc, r c₀ (left_mem_Icc.mpr c01), e1 0 l₀, sub_self, sub_zero] at i
  exact sub_eq_zero.mp i.symm

/-- The error of a ratio. -/
theorem ratio {x y a b : ℂ} {N δ w : ℝ} (w0 : 0 < w) (hb : ‖b‖ = w) (h1 : ‖x - a‖ ≤ N * δ) (h2 : ‖y - b‖ ≤ δ) (ha : ‖a‖ ≤ N * w) (N0 : 0 ≤ N) (sm : δ ≤ w / 2) : ‖x / y - a / b‖ ≤ 4 * N * δ / w := by
  have b0 : b ≠ 0 := norm_pos_iff.mp (hb ▸ w0)
  have low : w / 2 ≤ ‖y‖ := by
    have t := norm_sub_norm_le b y
    rw [norm_sub_rev, hb] at t
    linarith
  have y0 : y ≠ 0 := norm_pos_iff.mp ((half_pos w0).trans_le low)
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans h2
  have e : x / y - a / b = ((x - a) * b - a * (y - b)) / (y * b) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, hb, div_le_iff₀ (mul_pos ((half_pos w0).trans_le low) w0)]
  have n : ‖(x - a) * b - a * (y - b)‖ ≤ N * δ * w + N * w * δ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, hb]
      exact mul_le_mul_of_nonneg_right h1 w0.le
    · rw [norm_mul]
      exact mul_le_mul ha h2 (norm_nonneg _) (mul_nonneg N0 w0.le)
  refine n.trans ?_
  have c : 4 * N * δ / w * (w / 2 * w) ≤ 4 * N * δ / w * (‖y‖ * w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right low w0.le) (by positivity)
  refine le_trans (le_of_eq ?_) c
  field_simp
  ring

/-- **The same for chances.** It is given that the two sizes of space are in the ranges `s₀ … s₁` and `u … v`. Then the mean of any quantity `A` of the content is the mean over the mixture of the stories, up to `C ‖A‖ / κ`. For a question with the answers yes and no this is the chance of yes. Here `C` depends on the ranges, because the chance that the sizes are in them must not be zero. -/
theorem given_sizes (T0 : 0 < T) (c01 : c₀ ≤ c₁) (δ0 : 0 < δ) (f : Filling e e' h h' T c₀ c₁ δ) (g : Family e h T c₀ c₁ σ σs σc σsc σcc χ χs χc χsc)
    {s₀ s₁ u v : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s₁) (h2 : s₁ ≤ T) (k0 : c₀ ≤ u) (k1 : u ≤ v) (k2 : v ≤ c₁) (some : 0 < ∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ‖χ i s c‖ ^ 2) :
    ∃ C κ₀ : ℝ, 0 ≤ C ∧ 1 ≤ κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∀ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G →
      (∀ s ∈ Icc 0 T, Ψ s c₀ = ∑ i, wave κ (σ i) (χ i) s c₀) → (∀ c ∈ Icc c₀ c₁, Ψ 0 c = ∑ i, wave κ (σ i) (χ i) 0 c) → ∀ A : W →L[ℂ] W,
        ‖(∫ s in s₀..s₁, ∫ c in u..v, ⟪Ψ s c, A (Ψ s c)⟫_ℂ) / ((∫ s in s₀..s₁, ∫ c in u..v, ‖Ψ s c‖ ^ 2 : ℝ) : ℂ) -
          (∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪χ i s c, A (χ i s c)⟫_ℂ) / ((∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ‖χ i s c‖ ^ 2 : ℝ) : ℂ)‖ ≤ C * ‖A‖ / κ := by
  obtain ⟨C, K, C0, K1, all⟩ := exact_edges T0 c01 δ0 f g
  set w := ∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ‖χ i s c‖ ^ 2 with hw
  have o1 : ‖(1 : W →L[ℂ] W)‖ ≤ 1 := norm_id_le
  refine ⟨4 * C / w, max K (2 * C / w), by positivity, K1.trans (le_max_left _ _), fun κ hκ Ψ G so e1 e2 A => ?_⟩
  have κ0 : 0 < κ := one_pos.trans_le (K1.trans ((le_max_left _ _).trans hκ))
  have q := (all κ ((le_max_left _ _).trans hκ) Ψ G so e1 e2).2
  have sq : ∀ x : W, ⟪x, (1 : W →L[ℂ] W) x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    show ⟪x, x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have one := q 1 s₀ s₁ u v h0 h1 h2 k0 k1 k2
  simp only [sq, intervalIntegral.integral_ofReal] at one
  rw [← Complex.ofReal_sum, ← hw] at one
  have sm : C / κ ≤ w / 2 := by
    have := (le_max_right _ _).trans hκ
    rw [div_le_iff₀ some] at this
    rw [div_le_iff₀ κ0]
    linarith
  have big : ‖∑ i, ∫ s in s₀..s₁, ∫ c in u..v, ⟪χ i s c, A (χ i s c)⟫_ℂ‖ ≤ ‖A‖ * w := by
    rw [hw, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have p := plain_held (g.ride i) T0.le c01
    have ic : Icc s₀ s₁ ⊆ Icc 0 T := Icc_subset_Icc h0 h2
    have jc : Icc u v ⊆ Icc c₀ c₁ := Icc_subset_Icc k0 k2
    have l1 : ∫ s in s₀..s₁, ∫ c in u..v, ⟪χ i s c, A (χ i s c)⟫_ℂ = ∫ s in s₀..s₁, ∫ c in u..v, ⟪hold T c₀ c₁ (χ i) s c, A (hold T c₀ c₁ (χ i) s c)⟫_ℂ := by
      refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_
      rw [uIcc_of_le h1] at hs
      rw [uIcc_of_le k1] at hc
      simp only [hold_eq (f := χ i) (ic hs) (jc hc)]
    have l2 : ∫ s in s₀..s₁, ∫ c in u..v, ‖χ i s c‖ ^ 2 = ∫ s in s₀..s₁, ∫ c in u..v, ‖hold T c₀ c₁ (χ i) s c‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => ?_
      rw [uIcc_of_le h1] at hs
      rw [uIcc_of_le k1] at hc
      simp only [hold_eq (f := χ i) (ic hs) (jc hc)]
    have a1 : Continuous fun p : ℝ × ℝ => ⟪hold T c₀ c₁ (χ i) p.1 p.2, A (hold T c₀ c₁ (χ i) p.1 p.2)⟫_ℂ := p.b.inner (𝕜 := ℂ) (A.continuous.comp p.b)
    have a2 : Continuous fun p : ℝ × ℝ => ‖A‖ * ‖hold T c₀ c₁ (χ i) p.1 p.2‖ ^ 2 := continuous_const.mul (p.b.norm.pow 2)
    have i1 : Continuous fun s => ∫ c in u..v, ⟪hold T c₀ c₁ (χ i) s c, A (hold T c₀ c₁ (χ i) s c)⟫_ℂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ⟪hold T c₀ c₁ (χ i) s c, A (hold T c₀ c₁ (χ i) s c)⟫_ℂ) a1 _ _
    have i2 : Continuous fun s => ∫ c in u..v, ‖A‖ * ‖hold T c₀ c₁ (χ i) s c‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖A‖ * ‖hold T c₀ c₁ (χ i) s c‖ ^ 2) a2 _ _
    rw [l1, l2]
    calc _ ≤ ∫ s in s₀..s₁, ‖∫ c in u..v, ⟪hold T c₀ c₁ (χ i) s c, A (hold T c₀ c₁ (χ i) s c)⟫_ℂ‖ := intervalIntegral.norm_integral_le_integral_norm h1
      _ ≤ ∫ s in s₀..s₁, ∫ c in u..v, ‖A‖ * ‖hold T c₀ c₁ (χ i) s c‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on h1 (i1.norm.intervalIntegrable _ _) (i2.intervalIntegrable _ _) fun s _ => ?_
        have b1 : Continuous fun c => ⟪hold T c₀ c₁ (χ i) s c, A (hold T c₀ c₁ (χ i) s c)⟫_ℂ := by
          have := a1.comp (Continuous.prodMk_right s)
          exact this
        have b2 : Continuous fun c => ‖A‖ * ‖hold T c₀ c₁ (χ i) s c‖ ^ 2 := by
          have := a2.comp (Continuous.prodMk_right s)
          exact this
        refine (intervalIntegral.norm_integral_le_integral_norm k1).trans (intervalIntegral.integral_mono_on k1 (b1.norm.intervalIntegrable _ _) (b2.intervalIntegrable _ _) fun c _ => ?_)
        rw [pow_two]
        exact ask_le A le_rfl le_rfl
      _ = _ := by simp only [intervalIntegral.integral_const_mul]
  have fin := ratio (N := ‖A‖) (δ := C / κ) some (b := (w : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg some.le]) ((q A s₀ s₁ u v h0 h1 h2 k0 k1 k2).trans (le_of_eq (by ring)))
    (one.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right C0 o1) κ0.le)) big (norm_nonneg _) sm
  refine fin.trans (le_of_eq ?_)
  ring

end answers

#print axioms turning
#print axioms cross
#print axioms ask_le
#print axioms apart
#print axioms part_le
#print axioms ask_near
#print axioms no_mixing
#print axioms answers
#print axioms nothing_left
#print axioms Ride.sub
#print axioms only_these
#print axioms exact_edges
#print axioms there_are
#print axioms ratio
#print axioms given_sizes
end Mixedanswers
