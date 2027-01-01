import Everysize
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- **A state without time, looked at with a wave that changes.**

The earlier files have one heavy variable, the size of space. Here there are any number of them: the size, unevenness of space, heavy fields. The state `Ψ (q)` gives the content for each value of these variables and obeys one equation without time (`Timeless`),

`K⁻² ∑ η ∂² Ψ = V Ψ + (2 / K) h Ψ`.

`η` has the signs that relativity gives: the size counts with the other sign. `V` is the potential, `h q` the energy of the content, and `K` is large.

**What is proved.** Look at the state with a wave `f s` in the heavy variables that changes with a number `s`, and add up over these variables (`seen`). The result is a state of the content that depends on `s`. Its slope in `s` is exactly `- i` times the energy of the content, and a term that says how far `f` is from following the equation of the heavy variables (`change`, `seen_moves`). If this term is small, what one sees follows Schrödinger's equation (`sees`). Nothing is asked of the state except the equation.

What this does not show. Nothing is said yet about which waves are good enough. `Everyhistory` does this. -/
namespace Manyheavy
open scoped InnerProductSpace
open MeasureTheory Set ContinuousLinearMap Topology Function

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `f'` is the slope of `f` in the direction `e`, everywhere. -/
def Slope {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (e : ι → ℝ) (f f' : (ι → ℝ) → X) : Prop := ∀ q, HasDerivAt (fun t : ℝ => f (q + t • e)) (f' q) 0

omit [Fintype ι] in
/-- The slope along the whole line. -/
theorem Slope.line {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {e : ι → ℝ} {f f' : (ι → ℝ) → X} (d : Slope e f f') (q : ι → ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => f (q + t • e)) (f' (q + t • e)) t := by
  have a := d (q + t • e)
  rw [← sub_self t] at a
  have b := HasDerivAt.comp_sub_const t t a
  refine b.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
  show f (q + u • e) = f (q + t • e + (u - t) • e)
  congr 1
  rw [sub_smul, add_assoc, add_sub_cancel]

/-- **Two sums over the same things.** What is zero outside a bounded set can be added up first along the time or first over the heavy variables. -/
theorem exchange {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : ℝ} (ab : a ≤ b) {D : ℝ → (ι → ℝ) → X} {k : Set (ι → ℝ)} (kc : IsCompact k)
    (cont : ContinuousOn (uncurry D) (Icc a b ×ˢ univ)) (zero : ∀ s ∈ Icc a b, ∀ q ∉ k, D s q = 0) : ∫ s in a..b, ∫ q, D s q = ∫ q, ∫ s in a..b, D s q := by
  refine intervalIntegral_integral_swap ?_
  rw [uIoc_of_le ab]
  have e : (volume.restrict (Ioc a b)).prod (volume : Measure (ι → ℝ)) = (volume.prod volume).restrict (Ioc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e]
  have c : IntegrableOn (uncurry D) (Icc a b ×ˢ k) (volume.prod volume) := (cont.mono (prod_mono_right (subset_univ k))).integrableOn_compact (isCompact_Icc.prod kc)
  refine c.of_forall_diff_eq_zero (measurableSet_Ioc.prod MeasurableSet.univ) ?_
  rintro ⟨s, q⟩ ⟨⟨hs, _⟩, out⟩
  have hs' : s ∈ Icc a b := Ioc_subset_Icc_self hs
  exact zero s hs' q fun hq => out ⟨hs', hq⟩

/-- **A slope adds up to nothing** if what it belongs to is zero outside a bounded set. -/
theorem no_slope {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {e : ι → ℝ} {f f' : (ι → ℝ) → X} {k : Set (ι → ℝ)} (kc : IsCompact k) (cf : Continuous f) (cf' : Continuous f')
    (z : ∀ q ∉ k, f q = 0) (z' : ∀ q ∉ k, f' q = 0) (d : Slope e f f') : ∫ q, f' q = 0 := by
  have sf : Integrable f := cf.integrable_of_hasCompactSupport (HasCompactSupport.intro kc z)
  have step : ∀ q, ∫ t in (0 : ℝ)..1, f' (q + t • e) = f (q + e) - f q := fun q => by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => d.line q t) ((by fun_prop : Continuous fun t : ℝ => f' (q + t • e)).intervalIntegrable _ _)
    rw [this, one_smul, zero_smul, add_zero]
  have total : ∫ q, (f (q + e) - f q) = 0 := by
    rw [integral_sub (sf.comp_add_right e) sf, integral_add_right_eq_self (fun q => f q) e, sub_self]
  have k' : IsCompact ((fun p : ℝ × (ι → ℝ) => p.2 - p.1 • e) '' (Icc (0 : ℝ) 1 ×ˢ k)) := (isCompact_Icc.prod kc).image (by fun_prop)
  have ex := exchange (zero_le_one' ℝ) (D := fun t q => f' (q + t • e)) k' (by
    have : Continuous (uncurry fun (t : ℝ) (q : ι → ℝ) => f' (q + t • e)) := by
      show Continuous fun p : ℝ × (ι → ℝ) => f' (p.2 + p.1 • e)
      fun_prop
    exact this.continuousOn) fun t ht q hq => z' _ fun hk => hq ⟨(t, q + t • e), ⟨ht, hk⟩, by simp⟩
  simp only [step, total] at ex
  have same : ∀ t : ℝ, ∫ q, f' (q + t • e) = ∫ q, f' q := fun t => integral_add_right_eq_self (fun q => f' q) (t • e)
  simp only [same, intervalIntegral.integral_const, sub_zero, one_smul] at ex
  exact ex

/-- **The equation without time for any number of heavy variables** `q`, such as the size of space, its unevenness and heavy fields. `η` has the signs of the metric: in relativity the size has the other sign. `V` is the potential, and `h q` the energy of the content. -/
structure Timeless (K : ℝ) (η : ι → ℝ) (e : ι → ι → ℝ) (V : (ι → ℝ) → ℝ) (h : (ι → ℝ) → W →L[ℂ] W) (Ψ : (ι → ℝ) → W) (Ψ₁ Ψ₂ : ι → (ι → ℝ) → W) : Prop where
  cont : Continuous Ψ
  cont₁ : ∀ i, Continuous (Ψ₁ i)
  cont₂ : ∀ i, Continuous (Ψ₂ i)
  slope : ∀ i, Slope (e i) Ψ (Ψ₁ i)
  slope₁ : ∀ i, Slope (e i) (Ψ₁ i) (Ψ₂ i)
  no_time : ∀ q, ∑ i, (η i : ℂ) • Ψ₂ i q = ((K : ℂ) ^ 2 * (V q : ℂ)) • Ψ q + (2 * (K : ℂ)) • h q (Ψ q)

/-- **The slopes can be moved from the state to the wave one looks with.** -/
theorem moved [CompleteSpace W] {e : ι → ℝ} {k : Set (ι → ℝ)} (kc : IsCompact k) {f f₁ f₂ : (ι → ℝ) → ℂ} {Ψ Ψ₁ Ψ₂ : (ι → ℝ) → W} (cf : Continuous f) (cf₁ : Continuous f₁) (cf₂ : Continuous f₂)
    (cΨ : Continuous Ψ) (cΨ₁ : Continuous Ψ₁) (cΨ₂ : Continuous Ψ₂) (z : ∀ q ∉ k, f q = 0) (z₁ : ∀ q ∉ k, f₁ q = 0) (z₂ : ∀ q ∉ k, f₂ q = 0)
    (df : Slope e f f₁) (df₁ : Slope e f₁ f₂) (dΨ : Slope e Ψ Ψ₁) (dΨ₁ : Slope e Ψ₁ Ψ₂) : ∫ q, f₂ q • Ψ q = ∫ q, f q • Ψ₂ q := by
  have key := no_slope (e := e) kc (f := fun q => f₁ q • Ψ q - f q • Ψ₁ q) (f' := fun q => f₂ q • Ψ q - f q • Ψ₂ q) (by fun_prop) (by fun_prop)
    (fun q hq => by simp [z q hq, z₁ q hq]) (fun q hq => by simp [z q hq, z₂ q hq]) fun q => by
      have a := ((df₁ q).smul (dΨ q)).sub ((df q).smul (dΨ₁ q))
      simp only [zero_smul, add_zero] at a
      refine a.congr_deriv ?_
      abel_nf
  have i₁ : Integrable fun q => f₂ q • Ψ q := (cf₂.smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun q hq => by simp [z₂ q hq])
  have i₂ : Integrable fun q => f q • Ψ₂ q := (cf.smul cΨ₂).integrable_of_hasCompactSupport (HasCompactSupport.intro kc fun q hq => by simp [z q hq])
  rw [integral_sub i₁ i₂] at key
  exact sub_eq_zero.mp key

/-- **A wave one looks with**, which changes with a parameter `s` and is zero outside a bounded set: `f` with its slope `f'` in `s` and its slopes `f₁`, `f₂` in the heavy variables. -/
structure Look (T : ℝ) (k : Set (ι → ℝ)) (e : ι → ι → ℝ) (f f' : ℝ → (ι → ℝ) → ℂ) (f₁ f₂ : ι → ℝ → (ι → ℝ) → ℂ) : Prop where
  bounded : IsCompact k
  cont : ContinuousOn (uncurry f) (Icc 0 T ×ˢ univ)
  cont' : ContinuousOn (uncurry f') (Icc 0 T ×ˢ univ)
  cont₁ : ∀ i, ContinuousOn (uncurry (f₁ i)) (Icc 0 T ×ˢ univ)
  cont₂ : ∀ i, ContinuousOn (uncurry (f₂ i)) (Icc 0 T ×ˢ univ)
  zero : ∀ s ∈ Icc 0 T, ∀ q ∉ k, f s q = 0
  zero' : ∀ s ∈ Icc 0 T, ∀ q ∉ k, f' s q = 0
  zero₁ : ∀ i, ∀ s ∈ Icc 0 T, ∀ q ∉ k, f₁ i s q = 0
  zero₂ : ∀ i, ∀ s ∈ Icc 0 T, ∀ q ∉ k, f₂ i s q = 0
  moves : ∀ s ∈ Icc 0 T, ∀ q, HasDerivAt (fun s => f s q) (f' s q) s
  slope : ∀ i, ∀ s ∈ Icc 0 T, Slope (e i) (f s) (f₁ i s)
  slope₁ : ∀ i, ∀ s ∈ Icc 0 T, Slope (e i) (f₁ i s) (f₂ i s)

/-- What a state says about the content if the heavy variables are looked at with `f`. -/
noncomputable def seen (f : (ι → ℝ) → ℂ) (Ψ : (ι → ℝ) → W) : W := ∫ q, f q • Ψ q

/-- How far the wave is from following the equation of the heavy variables alone. -/
noncomputable def rest (K : ℝ) (η : ι → ℝ) (V : (ι → ℝ) → ℝ) (f f' : ℝ → (ι → ℝ) → ℂ) (f₂ : ι → ℝ → (ι → ℝ) → ℂ) (s : ℝ) (q : ι → ℝ) : ℂ :=
  f' s q + Complex.I / (2 * K) * ∑ i, (η i : ℂ) * f₂ i s q - Complex.I * K / 2 * (V q : ℂ) * f s q

omit [Fintype ι] in
/-- One moment of a wave one looks with. -/
theorem slice {X : Type*} [TopologicalSpace X] {T : ℝ} {g : ℝ → (ι → ℝ) → X} (cont : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T) : Continuous (g s) := by
  rw [← continuousOn_univ]
  exact cont.comp (f := fun q => (s, q)) (by fun_prop) fun q _ => ⟨hs, mem_univ q⟩

/-- **The equation without time as one sees it.** The slopes of the wave one looks with, added up with the signs of the metric, say as much as the potential and the energy of the content. -/
theorem both [CompleteSpace W] {K T : ℝ} {η : ι → ℝ} {e : ι → ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} {Ψ : (ι → ℝ) → W} {Ψ₁ Ψ₂ : ι → (ι → ℝ) → W}
    (so : Timeless K η e V h Ψ Ψ₁ Ψ₂) {k : Set (ι → ℝ)} {f f' : ℝ → (ι → ℝ) → ℂ} {f₁ f₂ : ι → ℝ → (ι → ℝ) → ℂ} (w : Look T k e f f' f₁ f₂) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ q, (∑ i, (η i : ℂ) * f₂ i s q) • Ψ q = ∫ q, (((K : ℂ) ^ 2 * (V q : ℂ) * f s q) • Ψ q + (2 * (K : ℂ) * f s q) • h q (Ψ q)) := by
  have small : ∀ {g : (ι → ℝ) → W}, Continuous g → (∀ q ∉ k, g q = 0) → Integrable g := fun cg zg => cg.integrable_of_hasCompactSupport (HasCompactSupport.intro w.bounded zg)
  have c := slice w.cont hs
  have c₂ := fun i => slice (w.cont₂ i) hs
  have cΨ := so.cont
  have z := w.zero s hs
  have z₂ := fun i => w.zero₂ i s hs
  have each : ∀ i, ∫ q, f₂ i s q • Ψ q = ∫ q, f s q • Ψ₂ i q := fun i =>
    moved w.bounded c (slice (w.cont₁ i) hs) (c₂ i) cΨ (so.cont₁ i) (so.cont₂ i) z (w.zero₁ i s hs) (z₂ i) (w.slope i s hs) (w.slope₁ i s hs) (so.slope i) (so.slope₁ i)
  have l : ∀ q, (∑ i, (η i : ℂ) * f₂ i s q) • Ψ q = ∑ i, (η i : ℂ) • f₂ i s q • Ψ q := fun q => by simp only [Finset.sum_smul, mul_smul]
  have r : ∀ q, ((K : ℂ) ^ 2 * (V q : ℂ) * f s q) • Ψ q + (2 * (K : ℂ) * f s q) • h q (Ψ q) = ∑ i, (η i : ℂ) • f s q • Ψ₂ i q := fun q => by
    have := congrArg (fun x => f s q • x) (so.no_time q)
    simp only [Finset.smul_sum, smul_add, smul_smul] at this
    rw [Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm], this]
    congr 2 <;> ring
  simp only [l, r]
  have a1 : ∀ i, Integrable fun q => (η i : ℂ) • f₂ i s q • Ψ q := fun i => (small ((c₂ i).smul cΨ) fun q hq => by simp [z₂ i q hq]).smul _
  have a2 : ∀ i, Integrable fun q => (η i : ℂ) • f s q • Ψ₂ i q := fun i => (small (c.smul (so.cont₂ i)) fun q hq => by simp [z q hq]).smul _
  rw [integral_finset_sum _ fun i _ => a1 i, integral_finset_sum _ fun i _ => a2 i]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_smul, integral_smul, each]

/-- **The change of what one sees, exactly.** The state obeys an equation without time. What one sees of it with a wave that changes still changes, by the energy of the content and by what the wave does not follow. -/
theorem change [CompleteSpace W] {K T : ℝ} (K0 : K ≠ 0) {η : ι → ℝ} {e : ι → ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (cV : Continuous V) (ch : Continuous h) {Ψ : (ι → ℝ) → W} {Ψ₁ Ψ₂ : ι → (ι → ℝ) → W}
    (so : Timeless K η e V h Ψ Ψ₁ Ψ₂) {k : Set (ι → ℝ)} {f f' : ℝ → (ι → ℝ) → ℂ} {f₁ f₂ : ι → ℝ → (ι → ℝ) → ℂ} (w : Look T k e f f' f₁ f₂) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∫ q, f' s q • Ψ q = -(Complex.I • ∫ q, f s q • h q (Ψ q)) + ∫ q, rest K η V f f' f₂ s q • Ψ q := by
  have small : ∀ {g : (ι → ℝ) → W}, Continuous g → (∀ q ∉ k, g q = 0) → Integrable g := fun cg zg => cg.integrable_of_hasCompactSupport (HasCompactSupport.intro w.bounded zg)
  have c := slice w.cont hs
  have c' := slice w.cont' hs
  have c₂ := fun i => slice (w.cont₂ i) hs
  have cΨ := so.cont
  have chΨ : Continuous fun q => h q (Ψ q) := ch.clm_apply cΨ
  have z := w.zero s hs
  have z' := w.zero' s hs
  have z₂ := fun i => w.zero₂ i s hs
  have sum := both so w hs
  have i1 : Integrable fun q => f' s q • Ψ q := small (c'.smul cΨ) fun q hq => by simp [z' q hq]
  have i2 : Integrable fun q => (∑ i, (η i : ℂ) * f₂ i s q) • Ψ q := small ((continuous_finset_sum _ fun i _ => continuous_const.mul (c₂ i)).smul cΨ) fun q hq => by simp [z₂ _ q hq]
  have i3 : Integrable fun q => ((V q : ℂ) * f s q) • Ψ q := small (((Complex.continuous_ofReal.comp cV).mul c).smul cΨ) fun q hq => by simp [z q hq]
  have i4 : Integrable fun q => f s q • h q (Ψ q) := small (c.smul chΨ) fun q hq => by simp [z q hq]
  have split : ∫ q, (((K : ℂ) ^ 2 * (V q : ℂ) * f s q) • Ψ q + (2 * (K : ℂ) * f s q) • h q (Ψ q)) = ((K : ℂ) ^ 2) • (∫ q, ((V q : ℂ) * f s q) • Ψ q) + (2 * (K : ℂ)) • ∫ q, f s q • h q (Ψ q) := by
    have a3 : Integrable fun q => ((K : ℂ) ^ 2) • ((V q : ℂ) * f s q) • Ψ q := i3.smul _
    have a4 : Integrable fun q => (2 * (K : ℂ)) • f s q • h q (Ψ q) := i4.smul _
    rw [← integral_smul, ← integral_smul, ← integral_add a3 a4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [smul_smul]
    congr 2
    ring
  have whole : ∫ q, rest K η V f f' f₂ s q • Ψ q = (∫ q, f' s q • Ψ q) + (Complex.I / (2 * K)) • (∫ q, (∑ i, (η i : ℂ) * f₂ i s q) • Ψ q) - (Complex.I * K / 2) • ∫ q, ((V q : ℂ) * f s q) • Ψ q := by
    have a5 : Integrable fun q => (Complex.I / (2 * K)) • (∑ i, (η i : ℂ) * f₂ i s q) • Ψ q := i2.smul _
    have a7 : Integrable fun q => f' s q • Ψ q + (Complex.I / (2 * K)) • (∑ i, (η i : ℂ) * f₂ i s q) • Ψ q := i1.add a5
    have a6 : Integrable fun q => (Complex.I * K / 2) • ((V q : ℂ) * f s q) • Ψ q := i3.smul _
    rw [← integral_smul, ← integral_smul, ← integral_add i1 a5, ← integral_sub a7 a6]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [rest, smul_smul, sub_smul, add_smul, mul_assoc]
  rw [whole, sum, split]
  have K1 : (K : ℂ) ≠ 0 := by exact_mod_cast K0
  match_scalars <;> field_simp <;> ring

omit [Fintype ι] in
/-- A sum over the heavy variables changes continuously with the parameter. -/
theorem smooth_sum [Fintype ι] {T : ℝ} {k : Set (ι → ℝ)} (kc : IsCompact k) {g : ℝ → (ι → ℝ) → ℂ} (cg : ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ)) (zg : ∀ s ∈ Icc 0 T, ∀ q ∉ k, g s q = 0) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) :
    ContinuousOn (fun s => ∫ q, g s q • Ψ q) (Icc 0 T) :=
  continuousOn_integral_of_compact_support kc (cg.smul (cΨ.comp continuous_snd).continuousOn) fun s q hs hq => by rw [zg s hs q hq, zero_smul]

/-- **What one sees has the slope one expects.** -/
theorem seen_moves [CompleteSpace W] {T : ℝ} {k : Set (ι → ℝ)} {e : ι → ι → ℝ} {f f' : ℝ → (ι → ℝ) → ℂ} {f₁ f₂ : ι → ℝ → (ι → ℝ) → ℂ} (w : Look T k e f f' f₁ f₂) {Ψ : (ι → ℝ) → W} (cΨ : Continuous Ψ) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun s => seen (f s) Ψ) (∫ q, f' s q • Ψ q) s := by
  have T0 : 0 ≤ T := (hs.1.trans hs.2).le
  have cm := smooth_sum w.bounded w.cont' w.zero' cΨ
  have cM : Continuous (IccExtend T0 ((Icc 0 T).restrict fun s => ∫ q, f' s q • Ψ q)) := (continuousOn_iff_continuous_restrict.mp cm).Icc_extend'
  obtain ⟨M, hM⟩ : ∃ M, M = IccExtend T0 ((Icc 0 T).restrict fun s => ∫ q, f' s q • Ψ q) := ⟨_, rfl⟩
  rw [← hM] at cM
  have at_in : ∀ u ∈ Icc 0 T, M u = ∫ q, f' u q • Ψ q := fun u hu => by rw [hM, IccExtend_of_mem T0 _ hu]; rfl
  have form : ∀ t ∈ Icc 0 T, seen (f t) Ψ = seen (f 0) Ψ + ∫ u in (0 : ℝ)..t, M u := fun t ht => by
    have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have one : ∀ q, ∫ u in (0 : ℝ)..t, f' u q • Ψ q = f t q • Ψ q - f 0 q • Ψ q := fun q => by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (E := W) (f := fun u => f u q • Ψ q) (fun u hu => ?_) ?_
      · rw [uIcc_of_le ht.1] at hu
        exact (w.moves u (sub hu) q).smul_const (Ψ q)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        exact (w.cont'.comp (f := fun u => (u, q)) (by fun_prop) fun u hu => ⟨sub hu, mem_univ q⟩).smul continuousOn_const
    have i : ∀ u ∈ Icc 0 T, Integrable fun q => f u q • Ψ q := fun u hu =>
      ((slice w.cont hu).smul cΨ).integrable_of_hasCompactSupport (HasCompactSupport.intro w.bounded fun q hq => by simp [w.zero u hu q hq])
    have swap := exchange ht.1 (D := fun u q => f' u q • Ψ q) w.bounded ((w.cont'.mono (prod_mono_left sub)).smul (cΨ.comp continuous_snd).continuousOn) fun u hu q hq => by
      show f' u q • Ψ q = 0
      rw [w.zero' u (sub hu) q hq, zero_smul]
    have same : ∫ u in (0 : ℝ)..t, M u = ∫ u in (0 : ℝ)..t, ∫ q, f' u q • Ψ q := intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le ht.1] at hu
      exact at_in u (sub hu)
    rw [same, swap]
    simp only [one]
    rw [integral_sub (i t ht) (i 0 ⟨le_rfl, T0⟩), seen, seen]
    abel
  have d : HasDerivAt (fun t => seen (f 0) Ψ + ∫ u in (0 : ℝ)..t, M u) (M s) s :=
    (intervalIntegral.integral_hasDerivAt_right (cM.intervalIntegrable _ _) cM.aestronglyMeasurable.stronglyMeasurableAtFilter cM.continuousAt).const_add _
  rw [at_in s (Ioo_subset_Icc_self hs)] at d
  exact d.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2) form)

/-- A self-adjoint energy does not change how far two states are apart. -/
theorem steady {H : W →L[ℂ] W} (self : ∀ x y, ⟪H x, y⟫_ℂ = ⟪x, H y⟫_ℂ) (x : W) : (⟪x, -(Complex.I • H x)⟫_ℂ).re = 0 := by
  have r : (⟪x, H x⟫_ℂ).im = 0 := by
    have a := self x x
    rw [← inner_conj_symm] at a
    have b := congrArg Complex.im a
    rw [Complex.conj_im] at b
    linarith
  rw [inner_neg_right, inner_smul_right, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, r]
  ring

/-- **Two states that follow almost the same law stay close.** -/
theorem close {T ε : ℝ} {H : ℝ → W →L[ℂ] W} (self : ∀ s ∈ Icc 0 T, ∀ x y, ⟪H s x, y⟫_ℂ = ⟪x, H s y⟫_ℂ) {x φ r : ℝ → W} (cx : ContinuousOn x (Icc 0 T)) (cφ : ContinuousOn φ (Icc 0 T))
    (dx : ∀ s ∈ Ioo 0 T, HasDerivAt x (-(Complex.I • H s (x s)) + r s) s) (dφ : ∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • H s (φ s))) s) (start : φ 0 = x 0) (small : ∀ s ∈ Ioo 0 T, ‖r s‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖x t - φ t‖ ≤ ε * t := by
  refine le_of_forall_pos_le_add fun m m0 => ?_
  have pos : ∀ s, 0 < ‖x s - φ s‖ ^ 2 + m ^ 2 := fun s => by positivity
  have falls : AntitoneOn (fun s => √(‖x s - φ s‖ ^ 2 + m ^ 2) - ε * s) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s => 2 * (⟪x s - φ s, r s⟫_ℂ).re / (2 * √(‖x s - φ s‖ ^ 2 + m ^ 2)) - ε) (convex_Icc 0 T) ?_ (fun s hs => ?_) fun s hs => ?_
    · exact ((((cx.sub cφ).norm.pow 2).add continuousOn_const).sqrt).sub (by fun_prop)
    · rw [interior_Icc] at hs
      have d := Anyinside.slope_square (f := fun s => x s - φ s) ((dx s hs).fun_sub (dφ s hs))
      have e : (⟪x s - φ s, -(Complex.I • H s (x s)) + r s - -(Complex.I • H s (φ s))⟫_ℂ).re = (⟪x s - φ s, r s⟫_ℂ).re := by
        have a : -(Complex.I • H s (x s)) + r s - -(Complex.I • H s (φ s)) = -(Complex.I • H s (x s - φ s)) + r s := by rw [map_sub, smul_sub]; abel
        rw [a, inner_add_right, Complex.add_re, steady (self s (Ioo_subset_Icc_self hs)), zero_add]
      rw [e] at d
      have l : HasDerivAt (fun s => ε * s) ε s := by simpa using (hasDerivAt_id s).const_mul ε
      exact (((d.add_const (m ^ 2)).sqrt (pos s).ne').sub l).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have root := Real.sqrt_pos.mpr (pos s)
      have n : ‖x s - φ s‖ ≤ √(‖x s - φ s‖ ^ 2 + m ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])
      have b : (⟪x s - φ s, r s⟫_ℂ).re ≤ ‖x s - φ s‖ * ‖r s‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have ε0 : 0 ≤ ε := (norm_nonneg _).trans (small s hs)
      have c : (⟪x s - φ s, r s⟫_ℂ).re ≤ √(‖x s - φ s‖ ^ 2 + m ^ 2) * ε := b.trans (mul_le_mul n (small s hs) (norm_nonneg _) root.le)
      rw [sub_nonpos, div_le_iff₀ (by positivity)]
      linarith
  have := falls ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [start, sub_self, norm_zero, mul_zero, sub_zero] at this
  have z : √((0 : ℝ) ^ 2 + m ^ 2) = m := by rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq m0.le]
  rw [z] at this
  have n : ‖x t - φ t‖ ≤ √(‖x t - φ t‖ ^ 2 + m ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])
  linarith

/-- **What one sees follows Schrödinger's equation if the wave one looks with is good enough.** The wave moves along a path `q₀`. `ε` says how far it is from following the equation of the heavy variables, and how much the energy of the content differs from the one on the path. Nothing is asked of the state except the equation without time. -/
theorem sees [CompleteSpace W] {K T ε : ℝ} (K0 : K ≠ 0) {η : ι → ℝ} {e : ι → ι → ℝ} {V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (cV : Continuous V) (ch : Continuous h) (self : ∀ q x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ)
    {Ψ : (ι → ℝ) → W} {Ψ₁ Ψ₂ : ι → (ι → ℝ) → W} (so : Timeless K η e V h Ψ Ψ₁ Ψ₂) {k : Set (ι → ℝ)} {f f' : ℝ → (ι → ℝ) → ℂ} {f₁ f₂ : ι → ℝ → (ι → ℝ) → ℂ} (w : Look T k e f f' f₁ f₂)
    {q₀ : ℝ → ι → ℝ} (small : ∀ s ∈ Icc 0 T, ‖-(Complex.I • ∫ q, f s q • (h q (Ψ q) - h (q₀ s) (Ψ q))) + ∫ q, rest K η V f f' f₂ s q • Ψ q‖ ≤ ε)
    {φ : ℝ → W} (cφ : ContinuousOn φ (Icc 0 T)) (dφ : ∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • h (q₀ s) (φ s))) s) (start : φ 0 = seen (f 0) Ψ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖seen (f t) Ψ - φ t‖ ≤ ε * t := by
  refine close (H := fun s => h (q₀ s)) (x := fun s => seen (f s) Ψ) (r := fun s => -(Complex.I • ∫ q, f s q • (h q (Ψ q) - h (q₀ s) (Ψ q))) + ∫ q, rest K η V f f' f₂ s q • Ψ q) (fun s _ => self _) (smooth_sum w.bounded w.cont w.zero so.cont) cφ (fun s hs => ?_) dφ start (fun s hs => small s (Ioo_subset_Icc_self hs)) ht
  have hs' := Ioo_subset_Icc_self hs
  have d := seen_moves w so.cont hs
  rw [change K0 cV ch so w hs'] at d
  refine d.congr_deriv ?_
  have c := slice w.cont hs'
  have i₁ : Integrable fun q => f s q • h q (Ψ q) := (c.smul (ch.clm_apply so.cont)).integrable_of_hasCompactSupport (HasCompactSupport.intro w.bounded fun q hq => by simp [w.zero s hs' q hq])
  have i₂ : Integrable fun q => f s q • Ψ q := (c.smul so.cont).integrable_of_hasCompactSupport (HasCompactSupport.intro w.bounded fun q hq => by simp [w.zero s hs' q hq])
  have i₃ : Integrable fun q => h (q₀ s) (f s q • Ψ q) := (h (q₀ s)).integrable_comp i₂
  have sum : ∫ q, f s q • (h q (Ψ q) - h (q₀ s) (Ψ q)) = (∫ q, f s q • h q (Ψ q)) - h (q₀ s) (seen (f s) Ψ) := by
    rw [seen, ← ContinuousLinearMap.integral_comp_comm _ i₂, ← integral_sub i₁ i₃]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [smul_sub, map_smul]
  beta_reduce
  rw [sum, smul_sub]
  abel

#print axioms Slope.line
#print axioms exchange
#print axioms no_slope
#print axioms moved
#print axioms slice
#print axioms both
#print axioms change
#print axioms smooth_sum
#print axioms seen_moves
#print axioms steady
#print axioms close
#print axioms sees
end Manyheavy
