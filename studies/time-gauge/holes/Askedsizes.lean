import Heavystates

/- **Ask a state without time only for the sizes of space. What is left of the content follows Schrödinger's equation.**

The setting is the one of `Anyinside`: the inside of a black hole with a content. The state `Ψ s c` solves the equation without time. Here `b = r - s` is the size of the sphere, and `c = a ^ 2 * b` holds the stretch `a` of the tube. Nothing is asked of the edges of the state. It need not be a sum of quick waves.

**The question.** At one size `s` of the sphere one asks for the other size `c`, and for the momentum that belongs to it. The laws of quantum theory do not allow both to be sharp. So the question has a window `g` of the width `δ`. The answer is a place for `c` and a momentum `κ / q`. Place and momentum together name one known black hole: the path `c = n + q ^ 2 * s` in the unit `q` of length along the tube, with the mass `2 m = r + n / q ^ 2`.

**What is proved** (`one`). After this answer the content is left in one state, `left`. Compare it with what the same answer leaves at the first size of the sphere. The two are joined by Schrödinger's equation with the energy of the content in this black hole. The error is at most `toll`. It is small if `κ` is large and the window is narrow, but not as narrow as `1 / κ`.

**Why it works.** The equation without time is used only inside of the window (`moves`). The large terms cancel because the window moves along the path of the black hole (`rate_sum`). What remains is Schrödinger's equation with a small disturbance (`slow`).

What this does not show. This file is about one answer. Its error is not yet compared with the chance of the answer. See `Askedall` and `Askedevery`. The question is chosen by hand, and the energy of the content is the one of relativity. -/
namespace Askedsizes
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem col {E : Type*} [TopologicalSpace E] {f : ℝ → ℝ → E} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (c : ℝ) : Continuous fun s => f s c := by
  have := hf.comp (Continuous.prodMk_left c)
  exact this

theorem row {E : Type*} [TopologicalSpace E] {f : ℝ → ℝ → E} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) (s : ℝ) : Continuous fun c => f s c := by
  have := hf.comp (Continuous.prodMk_right s)
  exact this

/-- **A window of the width `δ`.** It is a number `g u` with two continuous slopes, and it is zero outside of `(-δ, δ)`. It says how sharply the size `c` of space is asked. -/
structure Window (δ : ℝ) (g g₁ g₂ : ℝ → ℝ) : Prop where
  c : Continuous g
  c₁ : Continuous g₁
  c₂ : Continuous g₂
  d : ∀ u, HasDerivAt g (g₁ u) u
  d₁ : ∀ u, HasDerivAt g₁ (g₂ u) u
  zero : ∀ u, δ ≤ |u| → g u = 0
  zero₁ : ∀ u, δ ≤ |u| → g₁ u = 0
  zero₂ : ∀ u, δ ≤ |u| → g₂ u = 0

/-- The turning that undoes the wave with the momentum `κ / q`, seen through a window `g` around the place `n + q ^ 2 * s`. -/
noncomputable def eye (κ q : ℝ) (g : ℝ → ℝ) (n s c : ℝ) : ℂ := turn (κ * -(c / q + q * s)) * (g (c - (n + q ^ 2 * s)) : ℂ)

/-- **What is left of the content if the sizes of space are asked.** `F` is the state at one size of the sphere, as a function of the other size `c`. The answer is: `c` is near `n + q ^ 2 * s`, and the momentum that belongs to `c` is near `κ / q`. -/
noncomputable def left (κ q c₀ c₁ : ℝ) (g : ℝ → ℝ) (n s : ℝ) (F : ℝ → W) : W := ∫ c in c₀..c₁, eye κ q g n s c • F c

theorem eye_cont (κ q : ℝ) {g : ℝ → ℝ} (gc : Continuous g) (n : ℝ) : Continuous fun p : ℝ × ℝ => eye κ q g n p.1 p.2 :=
  ((Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p : ℝ × ℝ => -(p.2 / q + q * p.1))).mul (Complex.continuous_ofReal.comp (gc.comp (by fun_prop)))

theorem eye_row (κ q : ℝ) {g : ℝ → ℝ} (gc : Continuous g) (n s : ℝ) : Continuous fun c => eye κ q g n s c :=
  ((Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun c : ℝ => -(c / q + q * s))).mul (Complex.continuous_ofReal.comp (gc.comp (by fun_prop)))

theorem eye_norm (κ q : ℝ) (g : ℝ → ℝ) (n s c : ℝ) : ‖eye κ q g n s c‖ = |g (c - (n + q ^ 2 * s))| := by
  rw [eye, norm_mul, turn_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem real_slope {g : ℝ → ℝ} {g' x : ℝ} (d : HasDerivAt g g' x) : HasDerivAt (fun x => (g x : ℂ)) (g' : ℂ) x := d.ofReal_comp

theorem eye_c (κ q : ℝ) {g g₁ : ℝ → ℝ} (d : ∀ u, HasDerivAt g (g₁ u) u) (n s c : ℝ) :
    HasDerivAt (eye κ q g n s) (-(Complex.I * (κ / q : ℝ)) * eye κ q g n s c + eye κ q g₁ n s c) c := by
  have l : HasDerivAt (fun c => -(c / q + q * s)) (-(1 / q)) c := (((hasDerivAt_id c).div_const q).add_const (q * s)).neg
  have a := Heavyroad.spin (κ := κ) l
  have b := real_slope ((d (c - (n + q ^ 2 * s))).comp_sub_const c (n + q ^ 2 * s))
  refine (a.mul b).congr_deriv ?_
  unfold eye
  push_cast
  ring

theorem eye_s (κ q : ℝ) {g g₁ : ℝ → ℝ} (d : ∀ u, HasDerivAt g (g₁ u) u) (n s c : ℝ) :
    HasDerivAt (fun s => eye κ q g n s c) (-(Complex.I * (κ * q : ℝ)) * eye κ q g n s c - (q : ℂ) ^ 2 * eye κ q g₁ n s c) s := by
  have l : HasDerivAt (fun s => -(c / q + q * s)) (-(q * 1)) s := (((hasDerivAt_id s).const_mul q).const_add (c / q)).neg
  have l' : HasDerivAt (fun s => c - (n + q ^ 2 * s)) (-(q ^ 2 * 1)) s := (((hasDerivAt_id s).const_mul (q ^ 2)).const_add n).const_sub c
  have a := Heavyroad.spin (κ := κ) l
  have b := real_slope (HasDerivAt.comp s (d (c - (n + q ^ 2 * s))) l')
  refine (a.mul b).congr_deriv ?_
  unfold eye
  simp only [Function.comp]
  push_cast
  ring

/-- The window lies between the two edges. -/
theorem eye_edge {κ q δ c₀ c₁ n s : ℝ} {g : ℝ → ℝ} (z : ∀ u, δ ≤ |u| → g u = 0) (low : c₀ + δ ≤ n + q ^ 2 * s) (high : n + q ^ 2 * s + δ ≤ c₁) : eye κ q g n s c₀ = 0 ∧ eye κ q g n s c₁ = 0 := by
  constructor
  · rw [eye, z _ (le_abs.mpr (Or.inr (by linarith))), Complex.ofReal_zero, mul_zero]
  · rw [eye, z _ (le_abs.mpr (Or.inl (by linarith))), Complex.ofReal_zero, mul_zero]

theorem left_add (κ q c₀ c₁ : ℝ) {g : ℝ → ℝ} (gc : Continuous g) (n s : ℝ) {F F' : ℝ → W} (Fc : Continuous F) (Fc' : Continuous F') : left κ q c₀ c₁ g n s (fun c => F c + F' c) = left κ q c₀ c₁ g n s F + left κ q c₀ c₁ g n s F' := by
  have e := eye_row κ q gc n s
  simp only [left, smul_add]
  exact intervalIntegral.integral_add ((e.smul Fc).intervalIntegrable _ _) ((e.smul Fc').intervalIntegrable _ _)

theorem left_smul (κ q c₀ c₁ : ℝ) (g : ℝ → ℝ) (n s : ℝ) (z : ℂ) (F : ℝ → W) : left κ q c₀ c₁ g n s (fun c => z • F c) = z • left κ q c₀ c₁ g n s F := by
  simp only [left, smul_comm _ z]
  exact intervalIntegral.integral_smul _ _

theorem left_cont {κ q c₀ c₁ : ℝ} {g : ℝ → ℝ} (gc : Continuous g) (n : ℝ) {F : ℝ → ℝ → W} (Fc : Continuous fun p : ℝ × ℝ => F p.1 p.2) : Continuous fun s => left κ q c₀ c₁ g n s (F s) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => eye κ q g n s c • F s c) ((eye_cont κ q gc n).smul Fc) _ _

variable [CompleteSpace W]

theorem left_clm (κ q c₀ c₁ : ℝ) {g : ℝ → ℝ} (gc : Continuous g) (n s : ℝ) (H : W →L[ℂ] W) {F : ℝ → W} (Fc : Continuous F) : left κ q c₀ c₁ g n s (fun c => H (F c)) = H (left κ q c₀ c₁ g n s F) := by
  have e := eye_row κ q gc n s
  unfold left
  rw [← H.intervalIntegral_comp_comm ((e.smul Fc).intervalIntegrable _ _)]
  simp only [map_smul]

/-- The slope of the state inside of a window. -/
theorem slope_in {κ q c₀ c₁ n s : ℝ} (c01 : c₀ ≤ c₁) {g g₁ : ℝ → ℝ} (gc : Continuous g) (gc₁ : Continuous g₁) (d : ∀ u, HasDerivAt g (g₁ u) u) (e : eye κ q g n s c₀ = 0 ∧ eye κ q g n s c₁ = 0)
    {F F' : ℝ → W} (Fc : Continuous F) (Fc' : Continuous F') (dF : ∀ c ∈ Ioo c₀ c₁, HasDerivAt F (F' c) c) :
    left κ q c₀ c₁ g n s F' = (Complex.I * (κ / q : ℝ)) • left κ q c₀ c₁ g n s F - left κ q c₀ c₁ g₁ n s F := by
  have a := eye_row κ q gc n s
  have b := eye_row κ q gc₁ n s
  have r1 : Continuous fun c => eye κ q g n s c • F' c := a.smul Fc'
  have r2 : Continuous fun c => (Complex.I * (κ / q : ℝ)) • eye κ q g n s c • F c := (a.smul Fc).const_smul _
  have r3 : Continuous fun c => eye κ q g₁ n s c • F c := b.smul Fc
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun c => eye κ q g n s c • F c) (f' := fun c => eye κ q g n s c • F' c - ((Complex.I * (κ / q : ℝ)) • eye κ q g n s c • F c - eye κ q g₁ n s c • F c)) c01 (a.smul Fc).continuousOn
    (fun c hc => ((eye_c κ q d n s c).smul (dF c hc)).congr_deriv (by module)) ((r1.sub (r2.sub r3)).intervalIntegrable _ _)
  beta_reduce at i
  rw [e.1, e.2, zero_smul, zero_smul, sub_zero, intervalIntegral.integral_sub (r1.intervalIntegrable _ _) ((r2.sub r3).intervalIntegrable _ _), intervalIntegral.integral_sub (r2.intervalIntegrable _ _) (r3.intervalIntegrable _ _), intervalIntegral.integral_smul] at i
  exact sub_eq_zero.mp i

/-- The rate at which what is seen through the window changes with the size of the sphere, for the slope `G` of the state. -/
noncomputable def rate (κ q : ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (g g₁ : ℝ → ℝ) (Ψ G : ℝ → ℝ → W) (n s c : ℝ) : W :=
  eye κ q g n s c • (-((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s c (Ψ s c)))) + (-(Complex.I * (κ * q : ℝ)) * eye κ q g n s c - (q : ℂ) ^ 2 * eye κ q g₁ n s c) • G s c

omit [CompleteSpace W] in
theorem rate_cont (κ q : ℝ) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) {g g₁ : ℝ → ℝ} (gc : Continuous g) (gc₁ : Continuous g₁) {Ψ G : ℝ → ℝ → W} (Ψc : Continuous fun p : ℝ × ℝ => Ψ p.1 p.2) (Gc : Continuous fun p : ℝ × ℝ => G p.1 p.2) (n : ℝ) :
    Continuous fun p : ℝ × ℝ => rate κ q h g g₁ Ψ G n p.1 p.2 :=
  ((eye_cont κ q gc n).smul (((Ψc.const_smul (κ : ℂ)).sub (hc.clm_apply Ψc)).const_smul (κ : ℂ)).neg).add (((continuous_const.mul (eye_cont κ q gc n)).sub (continuous_const.mul (eye_cont κ q gc₁ n))).smul Gc)

omit [CompleteSpace W] in
theorem rate_is {κ q T c₀ c₁ : ℝ} {h : ℝ → ℝ → W →L[ℂ] W} {g g₁ : ℝ → ℝ} (d : ∀ u, HasDerivAt g (g₁ u) u) {Ψ G : ℝ → ℝ → W} (so : Timeless κ h T c₀ c₁ Ψ G) (n : ℝ) {s c : ℝ} (hs : s ∈ Ioo 0 T) (hc : c ∈ Ioo c₀ c₁) :
    HasDerivAt (fun s => eye κ q g n s c • G s c) (rate κ q h g g₁ Ψ G n s c) s := (eye_s κ q d n s c).smul (so.inward s hs c hc)

/-- All large terms of the rate cancel when it is added up over the window. -/
theorem rate_sum {κ q T δ c₀ c₁ n s : ℝ} (q0 : q ≠ 0) (c01 : c₀ ≤ c₁) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) {g g₁ g₂ : ℝ → ℝ} (w : Window δ g g₁ g₂)
    {Ψ G : ℝ → ℝ → W} (so : Timeless κ h T c₀ c₁ Ψ G) (hs : s ∈ Icc 0 T) (low : c₀ + δ ≤ n + q ^ 2 * s) (high : n + q ^ 2 * s + δ ≤ c₁) :
    ∫ c in c₀..c₁, rate κ q h g g₁ Ψ G n s c = (κ : ℂ) • left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c)) + (q : ℂ) ^ 2 • left κ q c₀ c₁ g₂ n s (Ψ s) := by
  have Ψc : Continuous fun c => Ψ s c := so.whole.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have Gc : Continuous fun c => G s c := so.whole'.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have hsc : Continuous fun c => h s c := hc.comp (by fun_prop : Continuous fun c : ℝ => (s, c))
  have hΨ : Continuous fun c => h s c (Ψ s c) := hsc.clm_apply Ψc
  have a := eye_row κ q w.c n s
  have a₁ := eye_row κ q w.c₁ n s
  have p1 := slope_in (κ := κ) c01 w.c w.c₁ w.d (eye_edge w.zero low high) Ψc Gc (so.along s hs)
  have p2 := slope_in (κ := κ) c01 w.c₁ w.c₂ w.d₁ (eye_edge w.zero₁ low high) Ψc Gc (so.along s hs)
  have i1 : IntervalIntegrable (fun c => eye κ q g n s c • Ψ s c) volume c₀ c₁ := (a.smul Ψc).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun c => eye κ q g n s c • h s c (Ψ s c)) volume c₀ c₁ := (a.smul hΨ).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun c => eye κ q g n s c • G s c) volume c₀ c₁ := (a.smul Gc).intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun c => eye κ q g₁ n s c • G s c) volume c₀ c₁ := (a₁.smul Gc).intervalIntegrable _ _
  have e : ∫ c in c₀..c₁, rate κ q h g g₁ Ψ G n s c = -((κ : ℂ) ^ 2) • left κ q c₀ c₁ g n s (Ψ s) + (κ : ℂ) • left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c)) - (Complex.I * (κ * q : ℝ)) • left κ q c₀ c₁ g n s (G s) - (q : ℂ) ^ 2 • left κ q c₀ c₁ g₁ n s (G s) := by
    have j1 : IntervalIntegrable (fun c => -((κ : ℂ) ^ 2) • eye κ q g n s c • Ψ s c) volume c₀ c₁ := i1.smul _
    have j2 : IntervalIntegrable (fun c => (κ : ℂ) • eye κ q g n s c • h s c (Ψ s c)) volume c₀ c₁ := i2.smul _
    have j3 : IntervalIntegrable (fun c => (Complex.I * (κ * q : ℝ)) • eye κ q g n s c • G s c) volume c₀ c₁ := i3.smul _
    have j4 : IntervalIntegrable (fun c => (q : ℂ) ^ 2 • eye κ q g₁ n s c • G s c) volume c₀ c₁ := i4.smul _
    have k := intervalIntegral.integral_sub ((j1.add j2).sub j3) j4
    rw [intervalIntegral.integral_sub (j1.add j2) j3, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_smul, intervalIntegral.integral_smul, intervalIntegral.integral_smul, intervalIntegral.integral_smul] at k
    refine Eq.trans (intervalIntegral.integral_congr fun c _ => ?_) k
    show rate κ q h g g₁ Ψ G n s c = -((κ : ℂ) ^ 2) • eye κ q g n s c • Ψ s c + (κ : ℂ) • eye κ q g n s c • h s c (Ψ s c) - (Complex.I * (κ * q : ℝ)) • eye κ q g n s c • G s c - (q : ℂ) ^ 2 • eye κ q g₁ n s c • G s c
    unfold rate
    module
  rw [e, p1, p2]
  have q0' : (q : ℂ) ≠ 0 := by exact_mod_cast q0
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  generalize left κ q c₀ c₁ g n s (Ψ s) = x
  generalize left κ q c₀ c₁ g₁ n s (Ψ s) = y
  have e1 : (Complex.I * (κ * q : ℝ)) • (Complex.I * (κ / q : ℝ)) • x = -((κ : ℂ) ^ 2) • x := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp
    linear_combination (κ : ℂ) ^ 2 * i2
  have e2 : (q : ℂ) ^ 2 • (Complex.I * (κ / q : ℝ)) • y = (Complex.I * (κ * q : ℝ)) • y := by
    rw [smul_smul]
    congr 1
    push_cast
    field_simp
  rw [smul_sub, smul_sub, e1, e2]
  module

/-- How what is left changes with the size of the sphere, for the slope `G` of the state. -/
theorem moves {κ q T δ c₀ c₁ n t : ℝ} (q0 : q ≠ 0) (c01 : c₀ ≤ c₁) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2) {g g₁ g₂ : ℝ → ℝ} (w : Window δ g g₁ g₂)
    {Ψ G : ℝ → ℝ → W} (so : Timeless κ h T c₀ c₁ Ψ G) (ht : t ∈ Icc 0 T) (low : ∀ s ∈ Icc 0 T, c₀ + δ ≤ n + q ^ 2 * s) (high : ∀ s ∈ Icc 0 T, n + q ^ 2 * s + δ ≤ c₁) :
    left κ q c₀ c₁ g n t (G t) - left κ q c₀ c₁ g n 0 (G 0) = ∫ s in (0 : ℝ)..t, ((κ : ℂ) • left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c)) + (q : ℂ) ^ 2 • left κ q c₀ c₁ g₂ n s (Ψ s)) := by
  have Rc : Continuous fun p : ℝ × ℝ => rate κ q h g g₁ Ψ G n p.1 p.2 := rate_cont κ q hc w.c w.c₁ so.whole so.whole' n
  have EG : Continuous fun p : ℝ × ℝ => eye κ q g n p.1 p.2 • G p.1 p.2 := (eye_cont κ q w.c n).smul so.whole'
  have EGc : ∀ c, Continuous fun s => eye κ q g n s c • G s c := fun c => col (f := fun s c => eye κ q g n s c • G s c) EG c
  have EGr : ∀ s, Continuous fun c => eye κ q g n s c • G s c := fun s => row (f := fun s c => eye κ q g n s c • G s c) EG s
  have one : ∀ c ∈ Ioo c₀ c₁, ∫ s in (0 : ℝ)..t, rate κ q h g g₁ Ψ G n s c = eye κ q g n t c • G t c - eye κ q g n 0 c • G 0 c := fun c hc =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (EGc c).continuousOn (fun s hs => rate_is w.d so n ⟨hs.1, hs.2.trans_le ht.2⟩ hc) ((col Rc c).intervalIntegrable _ _)
  have two : ∫ c in c₀..c₁, ∫ s in (0 : ℝ)..t, rate κ q h g g₁ Ψ G n s c = left κ q c₀ c₁ g n t (G t) - left κ q c₀ c₁ g n 0 (G 0) := by
    have sub : left κ q c₀ c₁ g n t (G t) - left κ q c₀ c₁ g n 0 (G 0) = ∫ c in c₀..c₁, (eye κ q g n t c • G t c - eye κ q g n 0 c • G 0 c) :=
      (intervalIntegral.integral_sub ((EGr t).intervalIntegrable _ _) ((EGr 0).intervalIntegrable _ _)).symm
    rw [sub, intervalIntegral.integral_of_le c01, intervalIntegral.integral_of_le c01, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo one
  rw [← two, ← swap_all Rc]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le ht.1] at hs
  have sT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  exact rate_sum q0 c01 hc w so sT (low s sT) (high s sT)

/-- A self-adjoint energy does not change the length. -/
theorem steady {H : W →L[ℂ] W} (self : adjoint H = H) (q : ℝ) (x y : W) : (⟪x, -(Complex.I • q • H x) + y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have e : (starRingEnd ℂ) ⟪x, H x⟫_ℂ = ⟪x, H x⟫_ℂ := by rw [inner_conj_symm, ← adjoint_inner_right, self]
  have i : (⟪x, H x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp e
  rw [inner_add_right, inner_neg_right, inner_smul_right, ← Complex.coe_smul, inner_smul_right, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_im]
  simp [i]

/-- **Schrödinger's equation with a small disturbance.** The square of the length is at most the one at the beginning and the squares of the disturbance, up to the number `e`. -/
theorem slow {T t : ℝ} (T0 : 0 < T) (ht : t ∈ Icc 0 T) {H : ℝ → W →L[ℂ] W} (self : ∀ s ∈ Icc 0 T, adjoint (H s) = H s) (q : ℝ) {f R : ℝ → W} (Rc : Continuous R)
    (d : ∀ s ∈ Icc 0 T, HasDerivAt f (-(Complex.I • q • H s (f s)) + R s) s) : ‖f t‖ ^ 2 ≤ Real.exp 1 * (‖f 0‖ ^ 2 + T * ∫ s in (0 : ℝ)..t, ‖R s‖ ^ 2) := by
  let u : ℝ → ℝ := fun s => Real.exp (-(s / T)) * ‖f s‖ ^ 2 - T * ∫ x in (0 : ℝ)..s, ‖R x‖ ^ 2
  have n2 : Continuous fun s => ‖R s‖ ^ 2 := Rc.norm.pow 2
  have du : ∀ s ∈ Icc 0 T, HasDerivAt u (Real.exp (-(s / T)) * (-(1 / T)) * ‖f s‖ ^ 2 + Real.exp (-(s / T)) * (2 * (⟪f s, R s⟫_ℂ).re) - T * ‖R s‖ ^ 2) s := fun s hs => by
    have a : HasDerivAt (fun s => Real.exp (-(s / T))) (Real.exp (-(s / T)) * (-(1 / T))) s := ((hasDerivAt_id s).div_const T).neg.exp
    have b := slope_square (d s hs)
    rw [steady (self s hs)] at b
    exact (a.mul b).sub ((intervalIntegral.integral_hasDerivAt_right (n2.intervalIntegrable _ _) n2.stronglyMeasurable.stronglyMeasurableAtFilter n2.continuousAt).const_mul T)
  have an : AntitoneOn u (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) (fun s hs => (du s hs).continuousAt.continuousWithinAt) (fun s hs => (du s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    rw [(du s hs).deriv]
    have e0 := Real.exp_pos (-(s / T))
    have e1 : Real.exp (-(s / T)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hs.1 T0.le))
    have c : (⟪f s, R s⟫_ℂ).re ≤ ‖f s‖ * ‖R s‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have y : 2 * (‖f s‖ * ‖R s‖) ≤ 1 / T * ‖f s‖ ^ 2 + T * ‖R s‖ ^ 2 := by
      have := mul_nonneg (one_div_pos.mpr T0).le (sq_nonneg (‖f s‖ - T * ‖R s‖))
      have e : 1 / T * (‖f s‖ - T * ‖R s‖) ^ 2 = 1 / T * ‖f s‖ ^ 2 - 2 * (‖f s‖ * ‖R s‖) + T * ‖R s‖ ^ 2 := by
        field_simp
        ring
      linarith
    have k : Real.exp (-(s / T)) * (2 * (⟪f s, R s⟫_ℂ).re) ≤ Real.exp (-(s / T)) * (1 / T * ‖f s‖ ^ 2 + T * ‖R s‖ ^ 2) := mul_le_mul_of_nonneg_left (by linarith) e0.le
    have l : Real.exp (-(s / T)) * (T * ‖R s‖ ^ 2) ≤ 1 * (T * ‖R s‖ ^ 2) := mul_le_mul_of_nonneg_right e1 (by positivity)
    nlinarith
  have k := an (left_mem_Icc.mpr T0.le) ht ht.1
  have u0 : u 0 = ‖f 0‖ ^ 2 := by simp [u]
  rw [u0] at k
  have e1 : Real.exp 1 * Real.exp (-(t / T)) ≥ 1 := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by
      have : t / T ≤ 1 := (div_le_one T0).mpr ht.2
      linarith)
  have e2 : Real.exp (-(t / T)) * ‖f t‖ ^ 2 ≤ ‖f 0‖ ^ 2 + T * ∫ s in (0 : ℝ)..t, ‖R s‖ ^ 2 := by
    show _ ≤ _
    have : u t = Real.exp (-(t / T)) * ‖f t‖ ^ 2 - T * ∫ x in (0 : ℝ)..t, ‖R x‖ ^ 2 := rfl
    linarith
  calc ‖f t‖ ^ 2 ≤ Real.exp 1 * Real.exp (-(t / T)) * ‖f t‖ ^ 2 := le_mul_of_one_le_left (by positivity) e1
    _ = Real.exp 1 * (Real.exp (-(t / T)) * ‖f t‖ ^ 2) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le

/-- **The bound for one answer.** `M` is a bound for the energy. The terms are small if `κ` is large and the window is narrow: the first slope of the window counts with `1 / κ`, the second slope too, and the third term is the change of the energy inside of the window. -/
noncomputable def toll (κ q T M c₀ c₁ : ℝ) (h : ℝ → ℝ → W →L[ℂ] W) (g g₁ g₂ : ℝ → ℝ) (Ψ : ℝ → ℝ → W) (t n : ℝ) : ℝ :=
  2 * (q / κ) ^ 2 * ‖left κ q c₀ c₁ g₁ n t (Ψ t)‖ ^ 2 + 2 * Real.exp 1 * ((q / κ) ^ 2 * ‖left κ q c₀ c₁ g₁ n 0 (Ψ 0)‖ ^ 2 +
    T * ∫ s in (0 : ℝ)..t, 3 * ((q ^ 2 / κ * M) ^ 2 * ‖left κ q c₀ c₁ g₁ n s (Ψ s)‖ ^ 2 + q ^ 2 * ‖left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + q ^ 2 * s) (Ψ s c))‖ ^ 2 + (q ^ 3 / κ) ^ 2 * ‖left κ q c₀ c₁ g₂ n s (Ψ s)‖ ^ 2))

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem three {a b c : W} : ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have n : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := norm_add₃_le
  have s := pow_le_pow_left₀ (norm_nonneg _) n 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
theorem two {a b : W} : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have s := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

omit [CompleteSpace W] in
theorem swing (z : ℝ) (x : W) : ‖(-(Complex.I * (z : ℂ))) • x‖ ^ 2 = z ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Ask only for the sizes of space. What is left of the content follows Schrödinger's equation.** `Ψ` is any solution of the equation without time. The answer is a place `n + q ^ 2 * t` for the size `c` and a momentum `κ / q`, both as sharp as the window `g` allows. Together they say which black hole it is, and `t` says how far its sphere has shrunk. The content is left in the state `left`. It is, up to `toll`, the state `v t` that Schrödinger's equation gives in this black hole, if it starts with what the same answer leaves at `t = 0`. -/
theorem one {κ q T δ M c₀ c₁ n t : ℝ} (κ0 : 0 < κ) (q0 : q ≠ 0) (T0 : 0 < T) (c01 : c₀ ≤ c₁) {h : ℝ → ℝ → W →L[ℂ] W} (hc : Continuous fun p : ℝ × ℝ => h p.1 p.2)
    (self : ∀ s ∈ Icc 0 T, adjoint (h s (n + q ^ 2 * s)) = h s (n + q ^ 2 * s)) (hM : ∀ s ∈ Icc 0 T, ‖h s (n + q ^ 2 * s)‖ ≤ M) {g g₁ g₂ : ℝ → ℝ} (w : Window δ g g₁ g₂)
    {Ψ G : ℝ → ℝ → W} (so : Timeless κ h T c₀ c₁ Ψ G) (ht : t ∈ Icc 0 T) (low : ∀ s ∈ Icc 0 T, c₀ + δ ≤ n + q ^ 2 * s) (high : ∀ s ∈ Icc 0 T, n + q ^ 2 * s + δ ≤ c₁)
    {v : ℝ → W} (start : v 0 = left κ q c₀ c₁ g n 0 (Ψ 0)) (law : ∀ s ∈ Icc 0 T, HasDerivAt v (-(Complex.I • q • h s (n + q ^ 2 * s) (v s))) s) :
    ‖left κ q c₀ c₁ g n t (Ψ t) - v t‖ ^ 2 ≤ toll κ q T M c₀ c₁ h g g₁ g₂ Ψ t n := by
  have mid : Continuous fun s => h s (n + q ^ 2 * s) := hc.comp (by fun_prop : Continuous fun s : ℝ => (s, n + q ^ 2 * s))
  have hΨ : Continuous fun p : ℝ × ℝ => h p.1 p.2 (Ψ p.1 p.2) := hc.clm_apply so.whole
  have mΨ : Continuous fun p : ℝ × ℝ => h p.1 (n + q ^ 2 * p.1) (Ψ p.1 p.2) := (mid.comp continuous_fst).clm_apply so.whole
  have dΨ : Continuous fun p : ℝ × ℝ => h p.1 p.2 (Ψ p.1 p.2) - h p.1 (n + q ^ 2 * p.1) (Ψ p.1 p.2) := hΨ.sub mΨ
  let x : ℝ → W := fun s => left κ q c₀ c₁ g n s (Ψ s)
  let z : ℝ → W := fun s => left κ q c₀ c₁ g₁ n s (Ψ s)
  let z₂ : ℝ → W := fun s => left κ q c₀ c₁ g₂ n s (Ψ s)
  let o : ℝ → W := fun s => left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c) - h s (n + q ^ 2 * s) (Ψ s c))
  let r : ℝ → W := fun s => (κ : ℂ) • left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c)) + (q : ℂ) ^ 2 • z₂ s
  have zc : Continuous z := left_cont w.c₁ n so.whole
  have z₂c : Continuous z₂ := left_cont w.c₂ n so.whole
  have oc : Continuous o := left_cont w.c n (F := fun s c => h s c (Ψ s c) - h s (n + q ^ 2 * s) (Ψ s c)) dΨ
  have rc : Continuous r := ((left_cont w.c n (F := fun s c => h s c (Ψ s c)) hΨ).const_smul (κ : ℂ)).add (z₂c.const_smul ((q : ℂ) ^ 2))
  let Y : ℝ → W := fun s => (-(Complex.I * ((q / κ : ℝ) : ℂ))) • (left κ q c₀ c₁ g n 0 (G 0) + ∫ y in (0 : ℝ)..s, r y)
  have dY : ∀ s, HasDerivAt Y ((-(Complex.I * ((q / κ : ℝ) : ℂ))) • r s) s := fun s =>
    ((intervalIntegral.integral_hasDerivAt_right (rc.intervalIntegrable _ _) rc.stronglyMeasurable.stronglyMeasurableAtFilter rc.continuousAt).const_add _).const_smul _
  have κ1 : (κ : ℂ) ≠ 0 := by exact_mod_cast κ0.ne'
  have q1 : (q : ℂ) ≠ 0 := by exact_mod_cast q0
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have rel : ∀ s ∈ Icc 0 T, x s = Y s + (-(Complex.I * ((q / κ : ℝ) : ℂ))) • z s := fun s hs => by
    have a := slope_in (κ := κ) c01 w.c w.c₁ w.d (eye_edge w.zero (low s hs) (high s hs)) (row so.whole s) (row so.whole' s) (so.along s hs)
    have b : left κ q c₀ c₁ g n s (G s) = left κ q c₀ c₁ g n 0 (G 0) + ∫ y in (0 : ℝ)..s, r y := eq_add_of_sub_eq' (moves q0 c01 hc w so hs low high)
    show x s = (-(Complex.I * ((q / κ : ℝ) : ℂ))) • (left κ q c₀ c₁ g n 0 (G 0) + ∫ y in (0 : ℝ)..s, r y) + _
    rw [← b, ← smul_add]
    have a' : left κ q c₀ c₁ g n s (G s) + z s = (Complex.I * ((κ / q : ℝ) : ℂ)) • x s := eq_sub_iff_add_eq.mp a
    rw [a', smul_smul]
    have : -(Complex.I * ((q / κ : ℝ) : ℂ)) * (Complex.I * ((κ / q : ℝ) : ℂ)) = 1 := by
      push_cast
      field_simp
      linear_combination -i2
    rw [this, one_smul]
  let H : ℝ → W →L[ℂ] W := fun s => h s (n + q ^ 2 * s)
  let R : ℝ → W := fun s => (-((q ^ 2 / κ : ℝ) : ℂ)) • H s (z s) + (-(Complex.I * ((q : ℝ) : ℂ))) • o s + (-(Complex.I * ((q ^ 3 / κ : ℝ) : ℂ))) • z₂ s
  have Rc : Continuous R := (((mid.clm_apply zc).const_smul _).add (oc.const_smul _)).add (z₂c.const_smul _)
  have dD : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => Y s - v s) (-(Complex.I • q • H s (Y s - v s)) + R s) s := fun s hs => by
    refine ((dY s).sub (law s hs)).congr_deriv ?_
    have a : left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c)) = H s (Y s) + (-(Complex.I * ((q / κ : ℝ) : ℂ))) • H s (z s) + o s := by
      have e1 := left_clm κ q c₀ c₁ w.c n s (H s) (row so.whole s)
      have e2 := left_add κ q c₀ c₁ w.c n s (row (f := fun s c => h s (n + q ^ 2 * s) (Ψ s c)) mΨ s) (row (f := fun s c => h s c (Ψ s c) - h s (n + q ^ 2 * s) (Ψ s c)) dΨ s)
      have e3 : H s (Y s) + (-(Complex.I * ((q / κ : ℝ) : ℂ))) • H s (z s) = H s (x s) := by
        have m : H s ((-(Complex.I * ((q / κ : ℝ) : ℂ))) • z s) = (-(Complex.I * ((q / κ : ℝ) : ℂ))) • H s (z s) := map_smul _ _ _
        rw [rel s hs, map_add, m]
      rw [e3, ← e1]
      refine Eq.trans ?_ e2
      congr 1
      funext c
      rw [add_sub_cancel]
    show (-(Complex.I * ((q / κ : ℝ) : ℂ))) • ((κ : ℂ) • left κ q c₀ c₁ g n s (fun c => h s c (Ψ s c)) + (q : ℂ) ^ 2 • z₂ s) - -(Complex.I • q • H s (v s)) = -(Complex.I • q • H s (Y s - v s)) + R s
    rw [a, map_sub, ← Complex.coe_smul q, ← Complex.coe_smul q]
    show _ = -(Complex.I • (q : ℂ) • (H s (Y s) - H s (v s))) + ((-((q ^ 2 / κ : ℝ) : ℂ)) • H s (z s) + (-(Complex.I * ((q : ℝ) : ℂ))) • o s + (-(Complex.I * ((q ^ 3 / κ : ℝ) : ℂ))) • z₂ s)
    generalize H s (Y s) = A
    generalize H s (z s) = B
    generalize H s (v s) = D
    generalize o s = E
    generalize z₂ s = F
    have k1 : -(Complex.I * ((q / κ : ℝ) : ℂ)) * (κ : ℂ) = -(Complex.I * (q : ℂ)) := by
      push_cast
      field_simp
    have k2 : -(Complex.I * ((q / κ : ℝ) : ℂ)) * (q : ℂ) ^ 2 = -(Complex.I * ((q ^ 3 / κ : ℝ) : ℂ)) := by
      push_cast
      field_simp
    have k3 : -(Complex.I * (q : ℂ)) * -(Complex.I * ((q / κ : ℝ) : ℂ)) = -((q ^ 2 / κ : ℝ) : ℂ) := by
      push_cast
      field_simp
      linear_combination i2
    rw [smul_add, smul_smul, smul_smul, k1, k2, smul_add, smul_add, smul_smul, k3]
    module
  have s1 := slow T0 ht self q Rc dD
  have D0 : ‖Y 0 - v 0‖ ^ 2 = (q / κ) ^ 2 * ‖z 0‖ ^ 2 := by
    have e : Y 0 - v 0 = -((-(Complex.I * ((q / κ : ℝ) : ℂ))) • z 0) := by
      have a : x 0 = v 0 := start.symm
      rw [← a, rel 0 (left_mem_Icc.mpr T0.le)]
      abel
    rw [e, norm_neg, swing]
  have Rb : ∫ s in (0 : ℝ)..t, ‖R s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..t, 3 * ((q ^ 2 / κ * M) ^ 2 * ‖z s‖ ^ 2 + q ^ 2 * ‖o s‖ ^ 2 + (q ^ 3 / κ) ^ 2 * ‖z₂ s‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on ht.1 ((Rc.norm.pow 2).intervalIntegrable _ _) ((continuous_const.mul (((continuous_const.mul (zc.norm.pow 2)).add (continuous_const.mul (oc.norm.pow 2))).add (continuous_const.mul (z₂c.norm.pow 2)))).intervalIntegrable _ _) fun s hs => three.trans ?_
    rw [swing, swing]
    have sT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have b : ‖(-((q ^ 2 / κ : ℝ) : ℂ)) • H s (z s)‖ ^ 2 ≤ (q ^ 2 / κ * M) ^ 2 * ‖z s‖ ^ 2 := by
      have l := (H s).le_of_opNorm_le (hM s sT) (z s)
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc q ^ 2 / κ * ‖H s (z s)‖ ≤ q ^ 2 / κ * (M * ‖z s‖) := mul_le_mul_of_nonneg_left l (by positivity)
        _ = _ := by ring
    linarith
  rw [D0] at s1
  have D1 : left κ q c₀ c₁ g n t (Ψ t) - v t = (Y t - v t) + (-(Complex.I * ((q / κ : ℝ) : ℂ))) • z t := by
    show x t - v t = _
    rw [rel t ht]
    abel
  rw [D1]
  refine two.trans ?_
  rw [swing]
  have s2 : Real.exp 1 * ((q / κ) ^ 2 * ‖z 0‖ ^ 2 + T * ∫ s in (0 : ℝ)..t, ‖R s‖ ^ 2) ≤ Real.exp 1 * ((q / κ) ^ 2 * ‖z 0‖ ^ 2 + T * ∫ s in (0 : ℝ)..t, 3 * ((q ^ 2 / κ * M) ^ 2 * ‖z s‖ ^ 2 + q ^ 2 * ‖o s‖ ^ 2 + (q ^ 3 / κ) ^ 2 * ‖z₂ s‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left Rb T0.le) _) (Real.exp_pos _).le
  have s3 := s1.trans s2
  show _ ≤ 2 * (q / κ) ^ 2 * ‖z t‖ ^ 2 + 2 * Real.exp 1 * ((q / κ) ^ 2 * ‖z 0‖ ^ 2 + T * ∫ s in (0 : ℝ)..t, 3 * ((q ^ 2 / κ * M) ^ 2 * ‖z s‖ ^ 2 + q ^ 2 * ‖o s‖ ^ 2 + (q ^ 3 / κ) ^ 2 * ‖z₂ s‖ ^ 2))
  linarith

#print axioms col
#print axioms row
#print axioms eye_cont
#print axioms eye_row
#print axioms eye_norm
#print axioms real_slope
#print axioms eye_c
#print axioms eye_s
#print axioms eye_edge
#print axioms left_add
#print axioms left_smul
#print axioms left_cont
#print axioms left_clm
#print axioms slope_in
#print axioms rate_cont
#print axioms rate_is
#print axioms rate_sum
#print axioms moves
#print axioms steady
#print axioms slow
#print axioms three
#print axioms two
#print axioms swing
#print axioms one
end Askedsizes
