import Heavyroad
import Twoedges

/- **There are states without time that carry a story in a black hole that the matter has changed.**

`Heavyroad` speaks about every state without time. This file shows that it does not speak about nothing. Let the mean energy of the matter be smaller than `κ` by a fixed part, `e ≤ 1 - δ`. Take any story of the content along the changed paths. Then for every large `κ` there is a solution of the equation without time that starts as the wave of the story, has a length that stays below a bound that does not depend on `κ`, and is equal to this wave over the whole rectangle, up to an error with the mean square `C / κ ^ 2` (`there_are`).

The proof uses the energy estimate of `Anyinside`. The mean energy enters it only through its relative slope, so there is no exponential of `κ` (`low`, `grow`, `edge_close`). That the wave solves the equation in the other order of the two slopes is shown in `mixed_on` and `waveC_s`. The solution exists by `Twoedges`.

What this does not show. The bounds are not worked out as numbers. The energies are bounded on the rectangle. -/
namespace Heavystates
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Heavyroad Topology

section mixed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The order of two slopes does not matter, here on a rectangle. -/
theorem mixed_on {T c₀ c₁ : ℝ} {f fc fs g : ℝ → ℝ → E} (gc : Continuous fun p : ℝ × ℝ => g p.1 p.2) (fsc : Continuous fun p : ℝ × ℝ => fs p.1 p.2)
    (d1 : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (f s) (fc s c) c) (d2 : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fun s => f s c) (fs s c) s)
    (d3 : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (fs s) (g s c) c) {s c : ℝ} (hs : s ∈ Ioo 0 T) (hc : c ∈ Ioo c₀ c₁) : HasDerivAt (fun s => fc s c) (g s c) s := by
  have gs : ∀ s, Continuous (g s) := fun s => gc.comp (Continuous.prodMk_right s)
  have gs' : ∀ c, Continuous fun s => g s c := fun c => gc.comp (Continuous.prodMk_left c)
  have fs' : ∀ c, Continuous fun s => fs s c := fun c => fsc.comp (Continuous.prodMk_left c)
  have key : ∀ t ∈ Ioo 0 T, fc t c = fc s c + ∫ x in s..t, g x c := fun t ht => by
    have su : uIcc s t ⊆ Ioo 0 T := (ordConnected_Ioo.uIcc_subset hs ht)
    have a : ∀ y ∈ Ioo c₀ c₁, f t y - f s y = (∫ x in s..t, fs x c) + ∫ z in c..y, ∫ x in s..t, g x z := fun y hy => by
      have sv : uIcc c y ⊆ Ioo c₀ c₁ := (ordConnected_Ioo.uIcc_subset hc hy)
      have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => d2 x (su hx) y hy) ((fs' y).intervalIntegrable s t)
      have j : ∀ x ∈ uIcc s t, fs x y = fs x c + ∫ z in c..y, g x z := fun x hx => by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz => d3 x (su hx) z (sv hz)) ((gs x).intervalIntegrable c y)]
        abel
      have inn : Continuous fun x => ∫ z in c..y, g x z := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := g) gc _ _
      rw [← i, intervalIntegral.integral_congr j, intervalIntegral.integral_add ((fs' c).intervalIntegrable _ _) (inn.intervalIntegrable _ _), swap_all gc]
    have l : HasDerivAt (fun y => f t y - f s y) (fc t c - fc s c) c := (d1 t ht c hc).sub (d1 s hs c hc)
    have inn : Continuous fun z => ∫ x in s..t, g x z := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun z x => g x z) (gc.comp continuous_swap) _ _
    have r : HasDerivAt (fun y => (∫ x in s..t, fs x c) + ∫ z in c..y, ∫ x in s..t, g x z) (∫ x in s..t, g x c) c :=
      (intervalIntegral.integral_hasDerivAt_right (inn.intervalIntegrable _ _) inn.stronglyMeasurable.stronglyMeasurableAtFilter inn.continuousAt).const_add _
    have r' := r.congr_of_eventuallyEq (f₁ := fun y => f t y - f s y) (Filter.mem_of_superset (Ioo_mem_nhds hc.1 hc.2) fun y hy => a y hy)
    rw [← l.unique r']
    abel
  have r : HasDerivAt (fun t => fc s c + ∫ x in s..t, g x c) (g s c) s :=
    (intervalIntegral.integral_hasDerivAt_right ((gs' c).intervalIntegrable _ _) (gs' c).stronglyMeasurable.stronglyMeasurableAtFilter (gs' c).continuousAt).const_add _
  exact r.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) fun t ht => key t ht)

end mixed

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The equation without time is `∂_s ∂_c Ψ = - pull Ψ`. -/
noncomputable def pull (κ : ℝ) (e : ℝ → ℝ → ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (s c : ℝ) : W →L[ℂ] W := (κ : ℂ) • ((κ : ℂ) • 1 - total κ e h s c)

/-- Its slope in `c`. -/
noncomputable def pull' (κ : ℝ) (e' : ℝ → ℝ → ℝ) (h' : ℝ → ℝ → W →L[ℂ] W) (s c : ℝ) : W →L[ℂ] W := (κ : ℂ) • -total κ e' h' s c

section numbers
variable {κ δ M M' E' : ℝ} {e e' : ℝ → ℝ → ℝ} {h h' : ℝ → ℝ → W →L[ℂ] W} {s c : ℝ}

omit [CompleteSpace W] in
theorem total_mean (κ : ℝ) (e : ℝ → ℝ → ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (s c : ℝ) (x : W) : (⟪x, total κ e h s c x⟫_ℂ).re = κ * e s c * ‖x‖ ^ 2 + (⟪x, h s c x⟫_ℂ).re := by
  show (⟪x, (κ * e s c : ℝ) • x + h s c x⟫_ℂ).re = _
  rw [← Complex.coe_smul, inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K]
  norm_cast

omit [CompleteSpace W] in
theorem mean_le (A : W →L[ℂ] W) (x : W) : |(⟪x, A x⟫_ℂ).re| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
  calc ‖x‖ * ‖A x‖ ≤ ‖x‖ * (‖A‖ * ‖x‖) := this
    _ = _ := by ring

omit [CompleteSpace W] in
theorem low (κ0 : 0 < κ) (big : 2 * M ≤ κ * δ) (he : e s c ≤ 1 - δ) (hh : ‖h s c‖ ≤ M) (x : W) : κ * (κ * δ / 2) * ‖x‖ ^ 2 ≤ (⟪x, pull κ e h s c x⟫_ℂ).re := by
  have a : (⟪x, pull κ e h s c x⟫_ℂ).re = κ * (κ * ‖x‖ ^ 2 - (κ * e s c * ‖x‖ ^ 2 + (⟪x, h s c x⟫_ℂ).re)) := by
    show (⟪x, (κ : ℂ) • ((κ : ℂ) • x - total κ e h s c x)⟫_ℂ).re = _
    rw [inner_smul_right, inner_sub_right, inner_smul_right, Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul, inner_self_eq_norm_sq_to_K, total_mean]
    norm_cast
  rw [a, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ κ0.le
  have b := (abs_le.mp (mean_le (h s c) x)).2
  have x2 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have c1 := mul_le_mul_of_nonneg_right hh x2
  have c2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he κ0.le) x2
  have c3 := mul_le_mul_of_nonneg_right big x2
  linarith

omit [CompleteSpace W] in
theorem grow (κ1 : 1 ≤ κ) (δ0 : 0 < δ) (M0 : 0 ≤ M') (big : 2 * M ≤ κ * δ) (he : e s c ≤ 1 - δ) (hh : ‖h s c‖ ≤ M) (he' : |e' s c| ≤ E') (hh' : ‖h' s c‖ ≤ M') (x : W) :
    (⟪x, pull' κ e' h' s c x⟫_ℂ).re ≤ 2 * (E' + M') / δ * (⟪x, pull κ e h s c x⟫_ℂ).re := by
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have E0 : 0 ≤ E' := (abs_nonneg _).trans he'
  have a : (⟪x, pull' κ e' h' s c x⟫_ℂ).re = κ * -(κ * e' s c * ‖x‖ ^ 2 + (⟪x, h' s c x⟫_ℂ).re) := by
    show (⟪x, (κ : ℂ) • -(total κ e' h' s c x)⟫_ℂ).re = _
    rw [inner_smul_right, inner_neg_right, Complex.re_ofReal_mul, Complex.neg_re, total_mean]
  have x2 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have b := (abs_le.mp (mean_le (h' s c) x)).1
  have c1 := mul_le_mul_of_nonneg_right hh' x2
  have c2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le.mp he').1 κ0.le) x2
  have c3 : M' * ‖x‖ ^ 2 ≤ κ * M' * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left M0 κ1) x2
  calc _ ≤ κ * (κ * (E' + M') * ‖x‖ ^ 2) := by
        rw [a]
        refine mul_le_mul_of_nonneg_left ?_ κ0.le
        linarith
    _ = 2 * (E' + M') / δ * (κ * (κ * δ / 2) * ‖x‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (low κ0 big he hh x) (by positivity)

end numbers

section close
variable {κ T c₀ c₁ δ M M' E' N : ℝ} {e e' : ℝ → ℝ → ℝ} {h h' : ℝ → ℝ → W →L[ℂ] W} {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc Ψ G : ℝ → ℝ → W}

/-- The slope of the wave in `c`. -/
noncomputable def waveC (κ : ℝ) (σ σc : ℝ → ℝ → ℝ) (χ χc : ℝ → ℝ → W) (s c : ℝ) : W := turn (κ * σ s c) • χc s c + (Complex.I * (κ * σc s c : ℝ)) • wave κ σ χ s c

/-- The mean energy and its slope, the rest of the energy and its slope, and numbers that bound them. -/
structure Matter (e e' : ℝ → ℝ → ℝ) (h h' : ℝ → ℝ → W →L[ℂ] W) (T c₀ c₁ δ M M' E' : ℝ) : Prop where
  c_e : Continuous fun p : ℝ × ℝ => e p.1 p.2
  c_e' : Continuous fun p : ℝ × ℝ => e' p.1 p.2
  c_h : Continuous fun p : ℝ × ℝ => h p.1 p.2
  c_h' : Continuous fun p : ℝ × ℝ => h' p.1 p.2
  e_c : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (e s) (e' s c) c
  h_c : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (h s) (h' s c) c
  self : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, adjoint (h s c) = h s c
  room : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, e s c ≤ 1 - δ
  b_h : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖h s c‖ ≤ M
  b_e' : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, |e' s c| ≤ E'
  b_h' : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖h' s c‖ ≤ M'

/-- The parts of a story are continuous on the whole plane. -/
structure Plain (σ σs σc : ℝ → ℝ → ℝ) (χ χs χc χsc : ℝ → ℝ → W) : Prop where
  a : Continuous fun p : ℝ × ℝ => σ p.1 p.2
  a₁ : Continuous fun p : ℝ × ℝ => σs p.1 p.2
  a₂ : Continuous fun p : ℝ × ℝ => σc p.1 p.2
  b : Continuous fun p : ℝ × ℝ => χ p.1 p.2
  b₁ : Continuous fun p : ℝ × ℝ => χs p.1 p.2
  b₂ : Continuous fun p : ℝ × ℝ => χc p.1 p.2
  b₃ : Continuous fun p : ℝ × ℝ => χsc p.1 p.2

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem Plain.tu (p : Plain σ σs σc χ χs χc χsc) (κ : ℝ) : Continuous fun p : ℝ × ℝ => turn (κ * σ p.1 p.2) := (Lawstands.turn_cont κ).comp p.a

omit [CompleteSpace W] in
theorem Plain.wave (p : Plain σ σs σc χ χs χc χsc) (κ : ℝ) : Continuous fun p : ℝ × ℝ => wave κ σ χ p.1 p.2 := (p.tu κ).smul p.b

omit [CompleteSpace W] in
theorem Plain.waveC (p : Plain σ σs σc χ χs χc χsc) (κ : ℝ) : Continuous fun p : ℝ × ℝ => waveC κ σ σc χ χc p.1 p.2 :=
  ((p.tu κ).smul p.b₂).add ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul p.a₂))).smul (p.wave κ))

/-- The wave of a story in the other order of the slopes. -/
theorem waveC_s (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (p : Plain σ σs σc χ χs χc χsc) (m : Matter e e' h h' T c₀ c₁ δ M M' E') {s c : ℝ} (hs : s ∈ Ioo 0 T) (hc : c ∈ Ioo c₀ c₁) :
    HasDerivAt (fun s => waveC κ σ σc χ χc s c) (-(pull κ e h s c (wave κ σ χ s c)) + turn (κ * σ s c) • χsc s c) s := by
  have tc : Continuous fun p : ℝ × ℝ => total κ e h p.1 p.2 := ((continuous_const.mul m.c_e).smul continuous_const).add m.c_h
  have vc : Continuous fun p : ℝ × ℝ => waveS κ σ σs χ χs p.1 p.2 :=
    (p.tu κ).smul (((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul p.a₁))).smul p.b).add p.b₁)
  have gc : Continuous fun p : ℝ × ℝ => -((κ : ℂ) • ((κ : ℂ) • wave κ σ χ p.1 p.2 - total κ e h p.1 p.2 (wave κ σ χ p.1 p.2))) + turn (κ * σ p.1 p.2) • χsc p.1 p.2 :=
    ((((p.wave κ).const_smul (κ : ℂ)).sub (tc.clm_apply (p.wave κ))).const_smul (κ : ℂ)).neg.add ((p.tu κ).smul p.b₃)
  exact mixed_on (T := T) (c₀ := c₀) (c₁ := c₁) (f := wave κ σ χ) (fc := waveC κ σ σc χ χc) (fs := waveS κ σ σs χ χs)
    (g := fun s c => -((κ : ℂ) • ((κ : ℂ) • wave κ σ χ s c - total κ e h s c (wave κ σ χ s c))) + turn (κ * σ s c) • χsc s c) gc vc
    (fun s hs c hc => wave_c o (Ioo_subset_Icc_self hs) hc) (fun s hs c hc => wave_s o hs hc) (fun s hs c hc => waveS_c o hs hc) hs hc

/-- The error on the edge `c`, for a solution that agrees with the wave on the two near edges. -/
theorem edge_close (T0 : 0 < T) (κ1 : 1 ≤ κ) (δ0 : 0 < δ) (big : 2 * M ≤ κ * δ) (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (p : Plain σ σs σc χ χs χc χsc) (m : Matter e e' h h' T c₀ c₁ δ M M' E')
    (so : Timeless κ (total κ e h) T c₀ c₁ Ψ G) (edge : ∀ s ∈ Icc 0 T, Ψ s c₀ = wave κ σ χ s c₀) (start : ∀ c ∈ Icc c₀ c₁, G 0 c = waveC κ σ σc χ χc 0 c)
    (hN : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖χsc s c‖ ≤ N) {c : ℝ} (hc : c ∈ Icc c₀ c₁) :
    (∫ x in c₀..c, ‖G T x - waveC κ σ σc χ χc T x‖ ^ 2) + κ * (κ * δ / 2) * ∫ s in (0 : ℝ)..T, ‖Ψ s c - wave κ σ χ s c‖ ^ 2 ≤ Real.exp (1 + 2 * (E' + M') / δ * (c₁ - c₀)) * (T * (T * ((c₁ - c₀) * N ^ 2))) := by
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have c01 : c₀ ≤ c₁ := hc.1.trans hc.2
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have E0 : 0 ≤ E' := (abs_nonneg _).trans (m.b_e' 0 l₀ c hc)
  have M0 : 0 ≤ M' := (norm_nonneg _).trans (m.b_h' 0 l₀ c hc)
  have N0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 l₀ c hc)
  have sub : Icc c₀ c ⊆ Icc c₀ c₁ := Icc_subset_Icc_right hc.2
  have sub' : Ioo c₀ c ⊆ Ioo c₀ c₁ := Ioo_subset_Ioo_right hc.2
  have tc : Continuous fun p : ℝ × ℝ => total κ e h p.1 p.2 := ((continuous_const.mul m.c_e).smul continuous_const).add m.c_h
  have tc' : Continuous fun p : ℝ × ℝ => total κ e' h' p.1 p.2 := ((continuous_const.mul m.c_e').smul continuous_const).add m.c_h'
  have Vc : Continuous fun p : ℝ × ℝ => pull κ e h p.1 p.2 := (continuous_const.sub tc).const_smul (κ : ℂ)
  have Vc' : Continuous fun p : ℝ × ℝ => pull' κ e' h' p.1 p.2 := tc'.neg.const_smul (κ : ℂ)
  have μ0 : 0 ≤ 2 * (E' + M') / δ := by positivity
  have lo := fun s (hs : s ∈ Icc 0 T) c (hc : c ∈ Icc c₀ c₁) x => low (x := x) κ0 big (m.room s hs c hc) (m.b_h s hs c hc)
  have key := energy (V := pull κ e h) (V' := pull' κ e' h') (D := fun s c => Ψ s c - wave κ σ χ s c) (u := fun s c => G s c - waveC κ σ σc χ χc s c) (ρ := fun s c => turn (κ * σ s c) • χsc s c)
    T0 hc.1 μ0 Vc Vc'
    (fun s hs c hc => ((((m.e_c s hs c (sub' hc)).const_mul κ).smul_const (ContinuousLinearMap.id ℂ W)).add (m.h_c s hs c (sub' hc))).const_sub _ |>.const_smul (κ : ℂ))
    (fun s hs c hc => by
      have i : adjoint (1 : W →L[ℂ] W) = 1 := star_one _
      have i' : adjoint (ContinuousLinearMap.id ℂ W) = ContinuousLinearMap.id ℂ W := star_one _
      rw [pull, total, map_smulₛₗ, map_sub, map_smulₛₗ, map_add, m.self s hs c (sub hc), ← Complex.coe_smul, map_smulₛₗ, i, i']
      simp only [Complex.conj_ofReal])
    (fun s hs c hc x => le_trans (by positivity) (lo s hs c (sub hc) x))
    (fun s hs c hc x => grow κ1 δ0 M0 big (m.room s hs c (sub hc)) (m.b_h s hs c (sub hc)) (m.b_e' s hs c (sub hc)) (m.b_h' s hs c (sub hc)) x)
    (so.whole.sub (p.wave κ)) (so.whole'.sub (p.waveC κ)) ((p.tu κ).smul p.b₃)
    (fun s hs c hc => (so.along s (Ioo_subset_Icc_self hs) c (sub' hc)).sub (wave_c o (Ioo_subset_Icc_self hs) (sub' hc)))
    (fun s hs c hc => ((so.inward s hs c (sub' hc)).sub (waveC_s o p m hs (sub' hc))).congr_deriv (by
      show -((κ : ℂ) • ((κ : ℂ) • Ψ s c - total κ e h s c (Ψ s c))) - (-((κ : ℂ) • ((κ : ℂ) • wave κ σ χ s c - total κ e h s c (wave κ σ χ s c))) + turn (κ * σ s c) • χsc s c) =
        -((κ : ℂ) • ((κ : ℂ) • (Ψ s c - wave κ σ χ s c) - total κ e h s c (Ψ s c - wave κ σ χ s c))) - turn (κ * σ s c) • χsc s c
      rw [map_sub]
      module))
    (fun s hs => sub_eq_zero.mpr (edge s hs)) (fun c hc => sub_eq_zero.mpr (start c (sub hc)))
  simp only [norm_smul, turn_norm, one_mul] at key
  have dc : Continuous fun s => Ψ s c - wave κ σ χ s c := by
    have := (so.whole.sub (p.wave κ)).comp (Continuous.prodMk_left c)
    exact this
  have Vd : Continuous fun s => (⟪Ψ s c - wave κ σ χ s c, pull κ e h s c (Ψ s c - wave κ σ χ s c)⟫_ℂ).re := by
    have := Complex.continuous_re.comp (dc.inner (𝕜 := ℂ) ((Vc.comp (Continuous.prodMk_left c)).clm_apply dc))
    exact this
  have first : κ * (κ * δ / 2) * ∫ s in (0 : ℝ)..T, ‖Ψ s c - wave κ σ χ s c‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, (⟪Ψ s c - wave κ σ χ s c, pull κ e h s c (Ψ s c - wave κ σ χ s c)⟫_ℂ).re := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on T0.le ((continuous_const.mul (dc.norm.pow 2)).intervalIntegrable _ _) (Vd.intervalIntegrable _ _) fun s hs => lo s hs c hc _
  have q : Continuous fun p : ℝ × ℝ => ‖χsc p.1 p.2‖ ^ 2 := p.b₃.norm.pow 2
  have inn : Continuous fun s => ∫ x in c₀..c, ‖χsc s x‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖χsc s c‖ ^ 2) q _ _
  have src : ∫ s in (0 : ℝ)..T, ∫ x in c₀..c, ‖χsc s x‖ ^ 2 ≤ T * ((c₁ - c₀) * N ^ 2) := by
    refine (intervalIntegral.integral_mono_on T0.le (inn.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun s hs => ?_).trans (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]))
    have ro : Continuous fun x => ‖χsc s x‖ ^ 2 := by
      have := q.comp (Continuous.prodMk_right s)
      exact this
    refine (intervalIntegral.integral_mono_on hc.1 (ro.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hN s hs x (sub hx)) 2).trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right hc.2 _) (by positivity)
  have pos : 0 ≤ ∫ s in (0 : ℝ)..T, ∫ x in c₀..c, ‖χsc s x‖ ^ 2 := intervalIntegral.integral_nonneg T0.le fun s _ => intervalIntegral.integral_nonneg hc.1 fun x _ => by positivity
  refine (add_le_add_left first _).trans (key.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) (mul_le_mul_of_nonneg_left src T0.le) (mul_nonneg T0.le pos) (Real.exp_pos _).le))
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right hc.2 c₀) μ0
  linarith

theorem Matter.short (m : Matter e e' h h' T c₀ c₁ δ M M' E') {t : ℝ} (ht : t ≤ T) : Matter e e' h h' t c₀ c₁ δ M M' E' := by
  have i : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht
  have i' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht
  exact ⟨m.c_e, m.c_e', m.c_h, m.c_h', fun s hs => m.e_c s (i' hs), fun s hs => m.h_c s (i' hs), fun s hs => m.self s (i hs), fun s hs => m.room s (i hs), fun s hs => m.b_h s (i hs), fun s hs => m.b_e' s (i hs), fun s hs => m.b_h' s (i hs)⟩

omit [CompleteSpace W] in
theorem time_short (so : Timeless κ h T c₀ c₁ Ψ G) {t : ℝ} (ht : t ≤ T) : Timeless κ h t c₀ c₁ Ψ G :=
  ⟨so.whole, so.whole', fun s hs => so.along s (Icc_subset_Icc_right ht hs), fun s hs => so.inward s (Ioo_subset_Ioo_right ht hs)⟩

/-- A number that bounds the errors. It does not depend on `κ`. -/
noncomputable def most (T c₀ c₁ δ M' E' N : ℝ) : ℝ := Real.exp (1 + 2 * (E' + M') / δ * (c₁ - c₀)) * (T * (T * ((c₁ - c₀) * N ^ 2)))

/-- The solution stays bounded, with a bound that does not depend on `κ`. -/
theorem stays_small (T0 : 0 < T) (κ1 : 1 ≤ κ) (δ0 : 0 < δ) (big : 2 * M ≤ κ * δ) (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc) (p : Plain σ σs σc χ χs χc χsc) (m : Matter e e' h h' T c₀ c₁ δ M M' E')
    (so : Timeless κ (total κ e h) T c₀ c₁ Ψ G) (edge : ∀ s ∈ Icc 0 T, Ψ s c₀ = wave κ σ χ s c₀) (start : ∀ c ∈ Icc c₀ c₁, G 0 c = waveC κ σ σc χ χc 0 c)
    (hN : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖χsc s c‖ ≤ N) {s c : ℝ} (hs : s ∈ Icc 0 T) (hc : c ∈ Icc c₀ c₁) :
    ‖Ψ s c - wave κ σ χ s c‖ ≤ ∫ x in c₀..c, ‖G s x - waveC κ σ σc χ χc s x‖ ∧ (0 < s → ‖Ψ s c - wave κ σ χ s c‖ ≤ ((c₁ - c₀) + most T c₀ c₁ δ M' E' N) / 2) := by
  have c01 : c₀ ≤ c₁ := hc.1.trans hc.2
  have sub' : Ioo c₀ c ⊆ Ioo c₀ c₁ := Ioo_subset_Ioo_right hc.2
  have Dc : Continuous fun x => Ψ s x - wave κ σ χ s x := by
    have := (so.whole.sub (p.wave κ)).comp (Continuous.prodMk_right s)
    exact this
  have uc : Continuous fun x => G s x - waveC κ σ σc χ χc s x := by
    have := (so.whole'.sub (p.waveC κ)).comp (Continuous.prodMk_right s)
    exact this
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.1 Dc.continuousOn (fun x hx => (so.along s hs x (sub' hx)).sub (wave_c o hs (sub' hx))) (uc.intervalIntegrable _ _)
  rw [edge s hs, sub_self, sub_zero] at i
  have a : ‖Ψ s c - wave κ σ χ s c‖ ≤ ∫ x in c₀..c, ‖G s x - waveC κ σ σc χ χc s x‖ := by
    rw [← i]
    exact intervalIntegral.norm_integral_le_integral_norm hc.1
  refine ⟨a, fun s0 => a.trans ?_⟩
  have t := Icc_subset_Icc_right (a := (0 : ℝ)) hs.2
  have k := edge_close s0 κ1 δ0 big (o.short hs.2) p (m.short hs.2) (time_short so hs.2) (fun x hx => edge x (t hx)) start (fun x hx => hN x (t hx)) hc
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have z : 0 ≤ κ * (κ * δ / 2) * ∫ x in (0 : ℝ)..s, ‖Ψ x c - wave κ σ χ x c‖ ^ 2 := mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs.1 fun _ _ => by positivity)
  have l : 0 ≤ (c₁ - c₀) * N ^ 2 := mul_nonneg (sub_nonneg.mpr c01) (by positivity)
  have mo : Real.exp (1 + 2 * (E' + M') / δ * (c₁ - c₀)) * (s * (s * ((c₁ - c₀) * N ^ 2))) ≤ most T c₀ c₁ δ M' E' N :=
    mul_le_mul_of_nonneg_left (mul_le_mul hs.2 (mul_le_mul_of_nonneg_right hs.2 l) (mul_nonneg hs.1 l) T0.le) (Real.exp_pos _).le
  have half : ∫ x in c₀..c, ‖G s x - waveC κ σ σc χ χc s x‖ ≤ ∫ x in c₀..c, (1 + ‖G s x - waveC κ σ σc χ χc s x‖ ^ 2) / 2 :=
    intervalIntegral.integral_mono_on hc.1 (uc.norm.intervalIntegrable _ _) (((continuous_const.add (uc.norm.pow 2)).div_const 2).intervalIntegrable _ _) fun x _ => by nlinarith [sq_nonneg (‖G s x - waveC κ σ σc χ χc s x‖ - 1)]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) ((uc.norm.pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, mul_one] at half
  refine half.trans ?_
  have := hc.2
  linarith

end close

section final
variable {T c₀ c₁ δ : ℝ} {e e' : ℝ → ℝ → ℝ} {h h' : ℝ → ℝ → W →L[ℂ] W} {σ σs σc σsc : ℝ → ℝ → ℝ} {χ χs χc χsc : ℝ → ℝ → W}

/-- **There are states without time that carry the story**, also if the matter changes the black hole. `1 - e ≥ δ > 0` says that the matter is not heavier than the black hole allows. Then for every large `κ` there is a solution `Ψ` of the equation without time that starts as the wave of the story, stays below a bound `B` that does not depend on `κ`, and is equal to the wave of the story up to an error with the mean square `C / κ ^ 2`. -/
theorem there_are (T0 : 0 < T) (c01 : c₀ ≤ c₁) (δ0 : 0 < δ) (o : Ride e h T c₀ c₁ σ σs σc σsc χ χs χc χsc)
    (ec : ContinuousOn (fun p : ℝ × ℝ => e p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) (ec' : ContinuousOn (fun p : ℝ × ℝ => e' p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁))
    (hc : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁)) (hc' : ContinuousOn (fun p : ℝ × ℝ => h' p.1 p.2) (Icc 0 T ×ˢ Icc c₀ c₁))
    (de : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (e s) (e' s c) c) (dh : ∀ s ∈ Ioo 0 T, ∀ c ∈ Ioo c₀ c₁, HasDerivAt (h s) (h' s c) c)
    (self : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, adjoint (h s c) = h s c) (room : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, e s c ≤ 1 - δ) :
    ∃ C B κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∃ Ψ G : ℝ → ℝ → W, Timeless κ (total κ e h) T c₀ c₁ Ψ G ∧ (∀ c ∈ Icc c₀ c₁, Ψ 0 c = wave κ σ χ 0 c) ∧
      (∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖Ψ s c‖ ≤ B) ∧ ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖hold T c₀ c₁ (fun s c => Ψ s c - wave κ σ χ s c) s c‖ ^ 2 ≤ C / κ ^ 2 := by
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := k.exists_bound_of_continuousOn hc
  obtain ⟨M', hM'⟩ := k.exists_bound_of_continuousOn hc'
  obtain ⟨E', hE'⟩ := k.exists_bound_of_continuousOn ec'
  obtain ⟨N, hN⟩ := k.exists_bound_of_continuousOn o.c_χsc
  obtain ⟨A, hA⟩ := k.exists_bound_of_continuousOn o.c_χ
  have l : c₀ ∈ Icc c₀ c₁ := left_mem_Icc.mpr c01
  have l₀ : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr T0.le
  have io := @Ioo_subset_Icc_self ℝ _ 0 T
  have io' := @Ioo_subset_Icc_self ℝ _ c₀ c₁
  have o' := o.held T0.le c01
  have p : Plain (hold T c₀ c₁ σ) (hold T c₀ c₁ σs) (hold T c₀ c₁ σc) (hold T c₀ c₁ χ) (hold T c₀ c₁ χs) (hold T c₀ c₁ χc) (hold T c₀ c₁ χsc) :=
    ⟨hold_cont T0.le c01 o.c_σ, hold_cont T0.le c01 o.c_σs, hold_cont T0.le c01 o.c_σc, hold_cont T0.le c01 o.c_χ, hold_cont T0.le c01 o.c_χs, hold_cont T0.le c01 o.c_χc, hold_cont T0.le c01 o.c_χsc⟩
  have m : Matter (hold T c₀ c₁ e) (hold T c₀ c₁ e') (hold T c₀ c₁ h) (hold T c₀ c₁ h') T c₀ c₁ δ M M' E' :=
    ⟨hold_cont T0.le c01 ec, hold_cont T0.le c01 ec', hold_cont T0.le c01 hc, hold_cont T0.le c01 hc',
      fun s hs c hc => by rw [hold_eq (io hs) (io' hc)]; exact hold_c (io hs) hc (de s hs c hc), fun s hs c hc => by rw [hold_eq (io hs) (io' hc)]; exact hold_c (io hs) hc (dh s hs c hc),
      fun s hs c hc => by rw [hold_eq hs hc]; exact self s hs c hc, fun s hs c hc => by rw [hold_eq hs hc]; exact room s hs c hc, fun s hs c hc => by rw [hold_eq hs hc]; exact hM (s, c) ⟨hs, hc⟩,
      fun s hs c hc => by rw [hold_eq hs hc]; exact hE' (s, c) ⟨hs, hc⟩, fun s hs c hc => by rw [hold_eq hs hc]; exact hM' (s, c) ⟨hs, hc⟩⟩
  have N1 : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖hold T c₀ c₁ χsc s c‖ ≤ N := fun s hs c hc => by rw [hold_eq hs hc]; exact hN (s, c) ⟨hs, hc⟩
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, c₀) ⟨l₀, l⟩)
  have same : ∀ κ, ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c = wave κ σ χ s c := fun κ s hs c hc => by simp only [Heavyroad.wave, hold_eq hs hc]
  refine ⟨(c₁ - c₀) * (2 * most T c₀ c₁ δ M' E' N / δ), A + |((c₁ - c₀) + most T c₀ c₁ δ M' E' N) / 2|, 1 + 2 * M / δ, by positivity, fun κ hκ => ?_⟩
  have κ1 : 1 ≤ κ := (le_add_of_nonneg_right (by positivity)).trans hκ
  have κ0 : 0 < κ := one_pos.trans_le κ1
  have big : 2 * M ≤ κ * δ := by
    have : 2 * M / δ ≤ κ := by linarith
    rwa [div_le_iff₀ δ0] at this
  have tc : Continuous fun p : ℝ × ℝ => total κ (hold T c₀ c₁ e) (hold T c₀ c₁ h) p.1 p.2 := ((continuous_const.mul m.c_e).smul continuous_const).add m.c_h
  have Vc : Continuous fun p : ℝ × ℝ => pull κ (hold T c₀ c₁ e) (hold T c₀ c₁ h) p.1 p.2 := (continuous_const.sub tc).const_smul (κ : ℂ)
  have fc : Continuous fun s => wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c₀ := by
    have := (p.wave κ).comp (Continuous.prodMk_left c₀)
    exact this
  have vc : Continuous fun c => waveC κ (hold T c₀ c₁ σ) (hold T c₀ c₁ σc) (hold T c₀ c₁ χ) (hold T c₀ c₁ χc) 0 c := by
    have := (p.waveC κ).comp (Continuous.prodMk_right 0)
    exact this
  obtain ⟨Ψ, G, w⟩ := Twoedges.there_is Vc c₀ fc vc
  have so : Timeless κ (total κ (hold T c₀ c₁ e) (hold T c₀ c₁ h)) T c₀ c₁ Ψ G := ⟨w.whole, w.slope, fun s _ c _ => w.along s c, fun s _ c _ => w.inward s c⟩
  have small := fun s (hs : s ∈ Icc 0 T) c (hc : c ∈ Icc c₀ c₁) => stays_small T0 κ1 δ0 big o' p m so (fun s _ => w.first s) (fun c _ => w.second c) N1 hs hc
  have zero : ∀ c ∈ Icc c₀ c₁, Ψ 0 c = wave κ σ χ 0 c := fun c hc => by
    have a := (small 0 l₀ c hc).1
    have z : ∫ x in c₀..c, ‖G 0 x - waveC κ (hold T c₀ c₁ σ) (hold T c₀ c₁ σc) (hold T c₀ c₁ χ) (hold T c₀ c₁ χc) 0 x‖ = 0 := by
      simp only [w.second, sub_self, norm_zero, intervalIntegral.integral_zero]
    rw [z] at a
    rw [← same κ 0 l₀ c hc]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp a)
  refine ⟨Ψ, G, ⟨w.whole, w.slope, fun s _ c _ => w.along s c, fun s hs c hc => ?_⟩, zero, fun s hs c hc => ?_, ?_⟩
  · have := so.inward s hs c hc
    rwa [total, hold_eq (io hs) (io' hc), hold_eq (io hs) (io' hc)] at this
  · have nw : ‖wave κ σ χ s c‖ ≤ A := by
      rw [Heavyroad.wave, norm_smul, turn_norm, one_mul]
      exact hA (s, c) ⟨hs, hc⟩
    rcases hs.1.eq_or_lt with z | z
    · rw [← z, zero c hc, z]
      exact nw.trans (le_add_of_nonneg_right (abs_nonneg _))
    · have b := (small s hs c hc).2 z
      rw [same κ s hs c hc] at b
      calc ‖Ψ s c‖ = ‖wave κ σ χ s c + (Ψ s c - wave κ σ χ s c)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add nw (b.trans (le_abs_self _)))
  · have d : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖hold T c₀ c₁ (fun s c => Ψ s c - wave κ σ χ s c) s c‖ ^ 2 = ‖Ψ s c - wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c‖ ^ 2 := fun s hs c hc => by
      rw [hold_eq hs hc, same κ s hs c hc]
    have q : Continuous fun p : ℝ × ℝ => ‖Ψ p.1 p.2 - wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) p.1 p.2‖ ^ 2 := (w.whole.sub (p.wave κ)).norm.pow 2
    have e1 : ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖hold T c₀ c₁ (fun s c => Ψ s c - wave κ σ χ s c) s c‖ ^ 2 = ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖Ψ s c - wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c‖ ^ 2 :=
      intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun c hc => d s (by rwa [uIcc_of_le T0.le] at hs) c (by rwa [uIcc_of_le c01] at hc)
    rw [e1, swap (f := fun s c => ‖Ψ s c - wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c‖ ^ 2) q T0.le c01]
    have inn : Continuous fun c => ∫ s in (0 : ℝ)..T, ‖Ψ s c - wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c‖ ^ 2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun c s => ‖Ψ s c - wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c‖ ^ 2) (q.comp continuous_swap) _ _
    refine (intervalIntegral.integral_mono_on c01 (inn.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) fun c hc => ?_).trans (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]))
    have b := edge_close T0 κ1 δ0 big o' p m so (fun s _ => w.first s) (fun c _ => w.second c) N1 hc
    have z : 0 ≤ ∫ x in c₀..c, ‖G T x - waveC κ (hold T c₀ c₁ σ) (hold T c₀ c₁ σc) (hold T c₀ c₁ χ) (hold T c₀ c₁ χc) T x‖ ^ 2 := intervalIntegral.integral_nonneg hc.1 fun _ _ => by positivity
    have b' : κ * (κ * δ / 2) * ∫ s in (0 : ℝ)..T, ‖Ψ s c - wave κ (hold T c₀ c₁ σ) (hold T c₀ c₁ χ) s c‖ ^ 2 ≤ most T c₀ c₁ δ M' E' N := (le_add_of_nonneg_left z).trans b
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith

end final

#print axioms mixed_on
#print axioms total_mean
#print axioms mean_le
#print axioms low
#print axioms grow
#print axioms Plain.tu
#print axioms Plain.wave
#print axioms Plain.waveC
#print axioms waveC_s
#print axioms edge_close
#print axioms Matter.short
#print axioms time_short
#print axioms stays_small
#print axioms there_are
end Heavystates
