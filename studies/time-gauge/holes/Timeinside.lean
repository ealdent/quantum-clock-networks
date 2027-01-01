import Anyinside
import Smoothstory
import Twoedges
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- **Inside of a black hole there are states without time in which any content follows Schrödinger's equation.**

Let the inside of a black hole have any content with the energy `h s c`. The energy may depend on both sizes of space, `b = r - s` and `c = a ^ 2 * b > 0`. It is bounded for each pair of sizes, self-adjoint, and has two continuous slopes in `c` (`Within`). Its levels may pass into each other.

Then there are states without time in which the sizes of space leave the content in the state that Schrödinger's equation gives (`Within.time`). In detail: Take any smooth family of starting states `ξ`, one for each mass. There is a family of stories `φ` that start with `ξ` and follow Schrödinger's equation with the energy `h` along the known inside of each black hole. For every large `κ` there is a solution `Ψ` of the equation without time, such that the sizes `s` and `c` leave the content in `φ s c` up to a factor of length one, with a mean square error of at most `C / κ ^ 2`. The number `C` does not depend on `κ`. The same holds at each single size of the sphere for `∂_c Ψ`. `κ` is the length of the tube divided by `2 G`, so for a fixed energy in the tube the error gets small if the tube is long. It grows with the square of this energy.

`bend` continues energies that are given only for positive `c`. It changes nothing on the rectangle where the equation is used.

What this does not show. The starting states and the values on the edge `c = c₀` are put in, so this is a statement about many states and not about all. Nothing is said about the direction in which the time runs. Space has only two sizes, without waves of gravity. Close to the centre this is not expected to be a good description. -/
namespace Timeinside
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Topology

/-- The third power of the positive part. -/
theorem cube_slope (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 3) (3 * max x 0 ^ 2) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]
    norm_num
  · subst h
    rw [max_self]
    have o : (fun x : ℝ => max x 0 ^ 3) =O[𝓝 0] fun x => ‖x - 0‖ ^ 3 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_pow, norm_pow, norm_norm, one_mul, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self y) (abs_nonneg y)
    have := (o.hasFDerivAt (by norm_num)).hasDerivAt
    simpa using this
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_pow 3 x).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

theorem square_slope (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]
    norm_num
  · subst h
    rw [max_self]
    have o : (fun x : ℝ => max x 0 ^ 2) =O[𝓝 0] fun x => ‖x - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_pow, norm_pow, norm_norm, one_mul, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self y) (abs_nonneg y)
    have := (o.hasFDerivAt (by norm_num)).hasDerivAt
    simpa using this
  · rw [max_eq_left h.le]
    refine ((hasDerivAt_pow 2 x).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

/-- A smooth number that is `c` for `c₀ ≤ c` and stays positive below. It is used to continue energies that are only given for positive `c`. -/
noncomputable def bend (c₀ c : ℝ) : ℝ := c + 4 / c₀ ^ 2 * max (c₀ - c) 0 ^ 3

noncomputable def bend₁ (c₀ c : ℝ) : ℝ := 1 - 12 / c₀ ^ 2 * max (c₀ - c) 0 ^ 2

noncomputable def bend₂ (c₀ c : ℝ) : ℝ := 24 / c₀ ^ 2 * max (c₀ - c) 0

theorem bend_slope (c₀ c : ℝ) : HasDerivAt (bend c₀) (bend₁ c₀ c) c := by
  have a := HasDerivAt.comp c (cube_slope (c₀ - c)) ((hasDerivAt_id c).const_sub c₀)
  refine ((hasDerivAt_id c).add (a.const_mul (4 / c₀ ^ 2))).congr_deriv ?_
  unfold bend₁
  ring

theorem bend_slope₂ (c₀ c : ℝ) : HasDerivAt (bend₁ c₀) (bend₂ c₀ c) c := by
  have a := HasDerivAt.comp c (square_slope (c₀ - c)) ((hasDerivAt_id c).const_sub c₀)
  refine ((a.const_mul (12 / c₀ ^ 2)).const_sub 1).congr_deriv ?_
  unfold bend₂
  ring

theorem bend_pos {c₀ : ℝ} (c0 : 0 < c₀) (c : ℝ) : 0 < bend c₀ c := by
  unfold bend
  rcases le_total c₀ c with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    norm_num
    linarith
  · rw [max_eq_left (sub_nonneg.mpr h)]
    set x := c₀ - c with hx
    have x0 : 0 ≤ x := sub_nonneg.mpr h
    have e : c + 4 / c₀ ^ 2 * x ^ 3 = (c₀ ^ 2 * (c₀ - x) + 4 * x ^ 3) / c₀ ^ 2 := by
      rw [hx]
      field_simp
      ring
    rw [e]
    refine div_pos ?_ (by positivity)
    have t := mul_nonneg (by positivity : 0 ≤ x + 2 / 3 * c₀) (sq_nonneg (x - c₀ / 3))
    have q : 0 ≤ x ^ 3 := by positivity
    have q' : 0 < c₀ ^ 3 := by positivity
    nlinarith

theorem bend_eq {c₀ c : ℝ} (h : c₀ ≤ c) : bend c₀ c = c := by
  unfold bend
  rw [max_eq_right (sub_nonpos.mpr h)]
  norm_num

theorem bend_eq₁ {c₀ c : ℝ} (h : c₀ ≤ c) : bend₁ c₀ c = 1 := by
  unfold bend₁
  rw [max_eq_right (sub_nonpos.mpr h)]
  norm_num

theorem bend_cont (c₀ : ℝ) : Continuous (bend c₀) := by unfold bend; fun_prop
theorem bend_cont₁ (c₀ : ℝ) : Continuous (bend₁ c₀) := by unfold bend₁; fun_prop
theorem bend_cont₂ (c₀ : ℝ) : Continuous (bend₂ c₀) := by unfold bend₂; fun_prop

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Any content behind the horizon.** `h s c` is the energy of the content for the sizes `b = r - s` and `c = a ^ 2 * b > 0` of space, in the pace in which the sphere shrinks evenly. It may depend on both sizes, it has two continuous slopes in `c`, and it may have any levels that pass into each other. -/
structure Within (h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W) : Prop where
  whole : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (univ ×ˢ Ioi 0)
  whole₁ : ContinuousOn (fun p : ℝ × ℝ => h₁ p.1 p.2) (univ ×ˢ Ioi 0)
  whole₂ : ContinuousOn (fun p : ℝ × ℝ => h₂ p.1 p.2) (univ ×ˢ Ioi 0)
  slope : ∀ s c, 0 < c → HasDerivAt (h s) (h₁ s c) c
  slope₂ : ∀ s c, 0 < c → HasDerivAt (h₁ s) (h₂ s c) c
  self : ∀ s c, 0 < c → adjoint (h s c) = h s c

section
variable {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W}

omit [CompleteSpace W] in
theorem along_bend {f : ℝ → ℝ → W →L[ℂ] W} (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Ioi 0)) {c₀ : ℝ} (c0 : 0 < c₀) : Continuous fun p : ℝ × ℝ => f p.1 (bend c₀ p.2) := by
  have m : Continuous fun p : ℝ × ℝ => (p.1, bend c₀ p.2) := continuous_fst.prodMk ((bend_cont c₀).comp continuous_snd)
  exact hf.comp_continuous m fun p => ⟨mem_univ _, bend_pos c0 _⟩

/-- Energies that are given for positive `c` can be continued to all `c`. -/
theorem Within.content (w : Within h h₁ h₂) {c₀ : ℝ} (c0 : 0 < c₀) :
    (Continuous fun p : ℝ × ℝ => h p.1 (bend c₀ p.2)) ∧ (Continuous fun p : ℝ × ℝ => bend₁ c₀ p.2 • h₁ p.1 (bend c₀ p.2)) ∧
      (Continuous fun p : ℝ × ℝ => bend₁ c₀ p.2 • (bend₁ c₀ p.2 • h₂ p.1 (bend c₀ p.2)) + bend₂ c₀ p.2 • h₁ p.1 (bend c₀ p.2)) ∧
      (∀ s c, HasDerivAt (fun c => h s (bend c₀ c)) (bend₁ c₀ c • h₁ s (bend c₀ c)) c) ∧
      ∀ s c, HasDerivAt (fun c => bend₁ c₀ c • h₁ s (bend c₀ c)) (bend₁ c₀ c • (bend₁ c₀ c • h₂ s (bend c₀ c)) + bend₂ c₀ c • h₁ s (bend c₀ c)) c := by
  have b1 : Continuous fun p : ℝ × ℝ => bend₁ c₀ p.2 := (bend_cont₁ c₀).comp continuous_snd
  have b2 : Continuous fun p : ℝ × ℝ => bend₂ c₀ p.2 := (bend_cont₂ c₀).comp continuous_snd
  have a1 := along_bend w.whole₁ c0
  refine ⟨along_bend w.whole c0, b1.smul a1, (b1.smul (b1.smul (along_bend w.whole₂ c0))).add (b2.smul a1), fun s c => ?_, fun s c => ?_⟩
  · exact (w.slope s _ (bend_pos c0 c)).scomp c (bend_slope c₀ c)
  · exact (bend_slope₂ c₀ c).smul ((w.slope₂ s _ (bend_pos c0 c)).scomp c (bend_slope c₀ c))

/-- On a rectangle with positive `c` the energy and its slope have bounds. -/
theorem Within.bounds (w : Within h h₁ h₂) {T c₀ c₁ : ℝ} (c0 : 0 < c₀) : ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖h s c‖ ≤ M ∧ ‖h₁ s c‖ ≤ M := by
  have sub : Icc 0 T ×ˢ Icc c₀ c₁ ⊆ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ) := prod_mono (subset_univ _) fun c hc => c0.trans_le hc.1
  have k : IsCompact (Icc 0 T ×ˢ Icc c₀ c₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A, hA⟩ := k.exists_bound_of_continuousOn (w.whole.mono sub)
  obtain ⟨B, hB⟩ := k.exists_bound_of_continuousOn (w.whole₁.mono sub)
  exact ⟨max (max A B) 0, le_max_right _ _, fun s hs c hc => ⟨(hA (s, c) ⟨hs, hc⟩).trans ((le_max_left _ _).trans (le_max_left _ _)), (hB (s, c) ⟨hs, hc⟩).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

omit [CompleteSpace W] in
theorem re_le {A : W →L[ℂ] W} {M : ℝ} (hA : ‖A‖ ≤ M) (x : W) : |(⟪x, A x⟫_ℂ).re| ≤ M * ‖x‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  calc ‖x‖ * ‖A x‖ ≤ ‖x‖ * (M * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hA x) (norm_nonneg _)
    _ = _ := by ring

theorem Within.known (w : Within h h₁ h₂) {T c₀ c₁ M : ℝ} (c0 : 0 < c₀) (M0 : 0 ≤ M) (b : ∀ s ∈ Icc 0 T, ∀ c ∈ Icc c₀ c₁, ‖h s c‖ ≤ M ∧ ‖h₁ s c‖ ≤ M) :
    Content (fun s c => h s (bend c₀ c)) (fun s c => bend₁ c₀ c • h₁ s (bend c₀ c)) T c₀ c₁ M M where
  whole := (w.content c0).1
  whole' := (w.content c0).2.1
  slope := (w.content c0).2.2.2.1
  self := fun s c => w.self s _ (bend_pos c0 c)
  below := fun s hs c hc x => by
    rw [bend_eq hc.1]
    exact (le_abs_self _).trans (re_le (b s hs c hc).1 x)
  falls := fun s hs c hc x => by
    rw [bend_eq hc.1, bend_eq₁ hc.1, one_smul]
    exact neg_le_of_abs_le (re_le (b s hs c hc).2 x)
  nonneg := M0

/-- **The stories of a content in all known black holes.** There is a family of stories `φ` with these properties. At `s = 0` they start with any given smooth family `ξ`. Along each path `c = n + s`, which is the known inside of a black hole with the mass fixed by `n`, the content follows Schrödinger's equation with its energy `h`, as long as `c₀ ≤ c`. The length of the state does not change. -/
theorem Within.stories (w : Within h h₁ h₂) {c₀ : ℝ} (c0 : 0 < c₀) {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c) :
    ∃ φ φc φs φcs : ℝ → ℝ → W, Story (fun s c => h s (bend c₀ c)) φ φc φs φcs ∧ (∀ c, φ 0 c = ξ c) ∧
      (∀ n s, c₀ ≤ n + s → HasDerivAt (fun s => φ s (n + s)) (-(Complex.I • h s (n + s) (φ s (n + s)))) s) ∧ ∀ n s, ‖φ s (n + s)‖ = ‖ξ n‖ := by
  obtain ⟨q, q₁, q₂, d, d₁⟩ := w.content c0
  obtain ⟨φ, φc, φs, φcs, a, ac, as, acs, dc, ds, dcs, law, start⟩ := Smoothstory.there_is q q₁ q₂ d d₁ ξc dξ dξ₁
  refine ⟨φ, φc, φs, φcs, ⟨a, ac, acs, dc, ds, dcs, fun s c => by rw [law, neg_smul]⟩, start, fun n s hn => ?_, fun n s => ?_⟩
  · have := (Smoothstory.along ac dc ds law start n).1 s
    rw [bend_eq hn, neg_smul] at this
    exact this
  · exact Smoothstory.along_norm (h := fun s c => h s (bend c₀ c)) (fun s c => w.self s _ (bend_pos c0 c)) ac dc ds law start n s

end

omit [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- One number bounds the error for all long tubes and all sizes of the sphere. -/
theorem size_bound {κ t T c₀ c₁ M : ℝ} {φcs : ℝ → ℝ → W} (w : Continuous fun p : ℝ × ℝ => φcs p.1 p.2) (t0 : 0 ≤ t) (tT : t ≤ T) (c01 : c₀ ≤ c₁) (M0 : 0 ≤ M) (big : 2 * M + 1 ≤ κ) :
    size κ t c₀ c₁ M M φcs ≤ Real.exp (1 + (c₁ - c₀)) * (T * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2) := by
  have q : Continuous fun p : ℝ × ℝ => ‖φcs p.1 p.2‖ ^ 2 := w.norm.pow 2
  have inn : Continuous fun s => ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖φcs s c‖ ^ 2) q _ _
  have pos : ∀ s, 0 ≤ ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2 := fun s => intervalIntegral.integral_nonneg c01 fun c _ => by positivity
  have le : ∫ s in (0 : ℝ)..t, ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl t0 tT (Filter.Eventually.of_forall pos) (inn.intervalIntegrable _ _)
  have a0 : 0 ≤ ∫ s in (0 : ℝ)..t, ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2 := intervalIntegral.integral_nonneg t0 fun s _ => pos s
  have r : M / (κ - M) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold size
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (mul_le_mul tT le a0 (t0.trans tT)) (mul_nonneg t0 a0) (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right r (sub_nonneg.mpr c01)
  linarith

/-- **The equation without time has a solution with the story of the content on two edges.** It is the only one with these values there (`Twoedges.only_one`). -/
theorem Within.solution {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Within h h₁ h₂) {c₀ : ℝ} (c0 : 0 < c₀) {φ φc φs φcs : ℝ → ℝ → W} (st : Story (fun s c => h s (bend c₀ c)) φ φc φs φcs) (κ : ℝ) :
    ∃ Ψ G : ℝ → ℝ → W, (∀ T c₁, Timeless κ (fun s c => h s (bend c₀ c)) T c₀ c₁ Ψ G ∧ Timeless κ h T c₀ c₁ Ψ G) ∧ (∀ s, Ψ s c₀ = wave κ φ s c₀) ∧ ∀ c, G 0 c = waveSlope κ φ φc 0 c := by
  have tc : Continuous fun p : ℝ × ℝ => turn (κ * (p.2 + p.1)) := (Lawstands.turn_cont κ).comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 + p.1)
  have wc : Continuous fun p : ℝ × ℝ => wave κ φ p.1 p.2 := tc.smul st.whole
  have wc' : Continuous fun p : ℝ × ℝ => waveSlope κ φ φc p.1 p.2 := tc.smul ((st.whole.const_smul (Complex.I * (κ : ℂ))).add st.wholec)
  have Vc : Continuous fun p : ℝ × ℝ => (κ : ℂ) • ((κ : ℂ) • (1 : W →L[ℂ] W) - h p.1 (bend c₀ p.2)) := (continuous_const.sub (w.content c0).1).const_smul (κ : ℂ)
  have f1 : Continuous fun s => wave κ φ s c₀ := by
    have := wc.comp (Continuous.prodMk_left c₀)
    exact this
  have f2 : Continuous fun c => waveSlope κ φ φc 0 c := by
    have := wc'.comp (Continuous.prodMk_right (0 : ℝ))
    exact this
  obtain ⟨Ψ, G, wv⟩ := Twoedges.there_is (V := fun s c => (κ : ℂ) • ((κ : ℂ) • (1 : W →L[ℂ] W) - h s (bend c₀ c))) Vc c₀ f1 f2
  have e : ∀ s c x, ((κ : ℂ) • ((κ : ℂ) • (1 : W →L[ℂ] W) - h s (bend c₀ c))) x = (κ : ℂ) • ((κ : ℂ) • x - h s (bend c₀ c) x) := fun s c x => rfl
  have i : ∀ s c, HasDerivAt (fun s => G s c) (-((κ : ℂ) • ((κ : ℂ) • Ψ s c - h s (bend c₀ c) (Ψ s c)))) s := fun s c => (wv.inward s c).congr_deriv (congrArg Neg.neg (e s c (Ψ s c)))
  have one : ∀ T c₁, Timeless κ (fun s c => h s (bend c₀ c)) T c₀ c₁ Ψ G := fun T c₁ => ⟨wv.whole, wv.slope, fun s _ c _ => wv.along s c, fun s _ c _ => i s c⟩
  have two : ∀ T c₁, Timeless κ h T c₀ c₁ Ψ G := fun T c₁ => ⟨wv.whole, wv.slope, fun s _ c _ => wv.along s c, fun s _ c hc => (i s c).congr_deriv (by rw [bend_eq hc.1.le])⟩
  exact ⟨Ψ, G, fun T c₁ => ⟨one T c₁, two T c₁⟩, wv.first, wv.second⟩

/-- The two errors with one number that does not depend on `κ`. -/
theorem errors {h h₁ : ℝ → ℝ → W →L[ℂ] W} {φ φc φs φcs Ψ G : ℝ → ℝ → W} {κ T c₀ c₁ M B Z : ℝ} (T0 : 0 < T) (c01 : c₀ ≤ c₁) (M0 : 0 ≤ M) (big : 2 * M + 1 ≤ κ)
    (ct : Content h h₁ T c₀ c₁ M M) (st : Story h φ φc φs φcs) (so : ∀ t, Timeless κ h t c₀ c₁ Ψ G)
    (edge : ∀ s, Ψ s c₀ = wave κ φ s c₀) (start : ∀ c, G 0 c = waveSlope κ φ φc 0 c)
    (hB : ∀ s ∈ Icc 0 T, ∫ c in c₀..c₁, ‖φc s c‖ ^ 2 ≤ B) (Z0 : 0 ≤ Z) (hZ : ∀ t ∈ Ioc 0 T, size κ t c₀ c₁ M M φcs ≤ Z) :
    (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + s))) • Ψ s c - φ s c‖ ^ 2) ≤ 2 * (c₁ - c₀) * Z / κ ^ 2 ∧
      ∀ t ∈ Ioc 0 T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + t))) • ((Complex.I * κ)⁻¹ • G t c) - φ t c‖ ^ 2 ≤ 2 * (Z + B) / κ ^ 2 := by
  have κ0 : 0 < κ := by linarith
  have κM : M < κ := by linarith
  have l0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  refine ⟨?_, fun t ht => ?_⟩
  · refine (in_mean T0 c01 κ0 κM ct st (so T) (fun s _ => edge s) fun c _ => start c).trans ?_
    have z := hZ T (right_mem_Ioc.mpr T0)
    have half : κ ^ 2 / 2 ≤ κ * (κ - M) := by nlinarith
    calc (c₁ - c₀) * size κ T c₀ c₁ M M φcs / (κ * (κ - M)) ≤ (c₁ - c₀) * Z / (κ ^ 2 / 2) := div_le_div₀ (mul_nonneg l0 Z0) (mul_le_mul_of_nonneg_left z l0) (by positivity) half
      _ = _ := by field_simp
  · have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have ct' : Content h h₁ t c₀ c₁ M M := ⟨ct.whole, ct.whole', ct.slope, ct.self, fun s hs => ct.below s (sub hs), fun s hs => ct.falls s (sub hs), ct.nonneg⟩
    refine (at_each_size ht.1 c01 κ0 κM ct' st (so t) (fun s _ => edge s) fun c _ => start c).trans ?_
    have z := hZ t ht
    have b := hB t (Ioc_subset_Icc_self ht)
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- **There is a time inside of a black hole for every content.** The story `φ` starts with any smooth family `ξ`, follows Schrödinger's equation along every known black hole as long as `c₀ ≤ c`, and keeps its length. For each large `κ` the equation without time has a solution in which the sizes of space leave the content in this story, up to an error that falls like one over `κ`. -/
theorem Within.time {h h₁ h₂ : ℝ → ℝ → W →L[ℂ] W} (w : Within h h₁ h₂) {T c₀ c₁ : ℝ} (T0 : 0 < T) (c0 : 0 < c₀) (c01 : c₀ ≤ c₁)
    {ξ ξ₁ ξ₂ : ℝ → W} (ξc : Continuous ξ₂) (dξ : ∀ c, HasDerivAt ξ (ξ₁ c) c) (dξ₁ : ∀ c, HasDerivAt ξ₁ (ξ₂ c) c) :
    ∃ φ : ℝ → ℝ → W, (Continuous fun p : ℝ × ℝ => φ p.1 p.2) ∧ (∀ c, φ 0 c = ξ c) ∧
      (∀ n s, c₀ ≤ n + s → HasDerivAt (fun s => φ s (n + s)) (-(Complex.I • h s (n + s) (φ s (n + s)))) s) ∧ (∀ n s, ‖φ s (n + s)‖ = ‖ξ n‖) ∧
      ∃ C κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ, κ₀ ≤ κ → ∃ Ψ G : ℝ → ℝ → W, Timeless κ h T c₀ c₁ Ψ G ∧
        (∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + s))) • Ψ s c - φ s c‖ ^ 2) ≤ C / κ ^ 2 ∧
        ∀ t ∈ Ioc 0 T, ∫ c in c₀..c₁, ‖turn (-(κ * (c + t))) • ((Complex.I * κ)⁻¹ • G t c) - φ t c‖ ^ 2 ≤ C / κ ^ 2 := by
  obtain ⟨φ, φc, φs, φcs, st, start, law, len⟩ := w.stories c0 ξc dξ dξ₁
  obtain ⟨M, M0, hM⟩ := w.bounds (T := T) (c₁ := c₁) c0
  have qc : Continuous fun p : ℝ × ℝ => ‖φc p.1 p.2‖ ^ 2 := st.wholec.norm.pow 2
  have innc : Continuous fun s => ∫ c in c₀..c₁, ‖φc s c‖ ^ 2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s c => ‖φc s c‖ ^ 2) qc _ _
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (innc.continuousOn (s := Icc 0 T))
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (1 + (c₁ - c₀)) * (T * ∫ s in (0 : ℝ)..T, ∫ c in c₀..c₁, ‖φcs s c‖ ^ 2) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := hZ ▸ mul_nonneg (Real.exp_pos _).le (mul_nonneg T0.le (intervalIntegral.integral_nonneg T0.le fun s _ => intervalIntegral.integral_nonneg c01 fun c _ => by positivity))
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.mpr T0.le))
  have l0 : 0 ≤ c₁ - c₀ := sub_nonneg.mpr c01
  have p0 : 0 ≤ 2 * (c₁ - c₀) * Z := by positivity
  refine ⟨φ, st.whole, start, law, len, 2 * (c₁ - c₀) * Z + 2 * (Z + B), 2 * M + 1, by linarith, fun κ big => ?_⟩
  obtain ⟨Ψ, G, so, edge, first⟩ := w.solution c0 st κ
  obtain ⟨e₁, e₂⟩ := errors (B := B) (Z := Z) T0 c01 M0 big (w.known c0 M0 hM) st (fun t => (so t c₁).1) edge first (fun s hs => (le_abs_self _).trans (hB s hs)) Z0
    fun t ht => hZ ▸ size_bound st.wholecs ht.1.le ht.2 c01 M0 big
  exact ⟨Ψ, G, (so T c₁).2, e₁.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)), fun t ht => (e₂ t ht).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))⟩

#print axioms cube_slope
#print axioms square_slope
#print axioms bend_slope
#print axioms bend_slope₂
#print axioms bend_pos
#print axioms bend_eq
#print axioms bend_eq₁
#print axioms bend_cont
#print axioms bend_cont₁
#print axioms bend_cont₂
#print axioms along_bend
#print axioms Within.content
#print axioms Within.bounds
#print axioms re_le
#print axioms Within.known
#print axioms Within.stories
#print axioms size_bound
#print axioms Within.solution
#print axioms errors
#print axioms Within.time
end Timeinside
