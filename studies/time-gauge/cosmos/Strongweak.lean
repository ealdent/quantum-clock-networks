import Anylaw
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/- **The usual equation without time gives the weak one, and a law on an open set is enough.**

`Anylaw` asks the equation without time in its weak form: the slopes stand at the wave one looks with, and not at the state. One usually writes the slopes at the state,

`K⁻² ∑ G ∂∂Ψ + 2 i K⁻¹ ∑ b ∂Ψ + K⁻² ∑ a ∂Ψ + (K⁻² r + i K⁻¹ d) Ψ = V Ψ + 2 K⁻¹ h Ψ`.

The coefficients are often smooth only on an open set `U`, for example where the size of space is positive.

**What is proved.** A state that solves the usual equation on `U` obeys the weak one in every compact part `k` of `U` (`strong_weak`). The weak law has `first j = 2 ∑ ∂ᵢ Gᵢⱼ - aⱼ`, `fade = ∑ ∂ᵢ bᵢ - d / 2` and `tail = ∑ ∂ᵢ ∂ⱼ Gᵢⱼ - ∑ ∂ᵢ aᵢ + r` (`weak`). The weak equation in `k` depends only on what the law and the state are in `k` (`obeys_same`). There is a smooth function that is one on `k` and zero outside a compact part of `U` (`cut`). With it, a law that is smooth on `U` and a state that is continuous on `U` can be replaced by a law that is smooth everywhere and a state that is continuous everywhere, and nothing changes in `k` (`whole`). `strong_whole` puts all this together.

What this does not show. It is not shown that the usual equation has a solution. It is not shown that a state that obeys the weak equation has slopes. The new law and the new state say nothing about the old ones outside `k`, and the new metric can be zero there. -/
namespace Strongweak
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Anylaw

variable {ι : Type*} [Fintype ι] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-! ### Part A. The usual equation gives the weak one -/

/-- `f'` is the slope of `f` in the direction `e` at the points of `U`. -/
def SlopeOn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Set (ι → ℝ)) (e : ι → ℝ) (f f' : (ι → ℝ) → X) : Prop := ∀ q ∈ U, HasDerivAt (fun t : ℝ => f (q + t • e)) (f' q) 0

omit [Fintype ι] in
/-- A function that is continuous on an open set and zero outside a compact part of it is continuous everywhere. -/
theorem glue {X : Type*} [NormedAddCommGroup X] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {g : (ι → ℝ) → X} (cg : ContinuousOn g U) (z : ∀ q ∉ k, g q = 0) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun q => ?_
  by_cases hq : q ∈ k
  · exact cg.continuousAt (Uo.mem_nhds (kU hq))
  · have : g =ᶠ[𝓝 q] fun _ => 0 := Filter.eventuallyEq_of_mem (kc.isClosed.isOpen_compl.mem_nhds hq) fun p hp => z p hp
    exact continuousAt_const.congr this.symm

omit [Fintype ι] in
/-- Slopes on an open set are slopes everywhere if the function and its slope are zero outside a compact part of this set. -/
theorem slope_all {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U k : Set (ι → ℝ)} (kc : IsCompact k) (kU : k ⊆ U) {e : ι → ℝ} {g g' : (ι → ℝ) → X} (z : ∀ q ∉ k, g q = 0) (z' : ∀ q ∉ k, g' q = 0) (d : SlopeOn U e g g') : Slope e g g' := fun q => by
  by_cases hq : q ∈ k
  · exact d q (kU hq)
  · rw [z' q hq]
    have c : Filter.Tendsto (fun t : ℝ => q + t • e) (𝓝 0) (𝓝 q) := by
      have : Continuous fun t : ℝ => q + t • e := by fun_prop
      simpa using this.tendsto 0
    have : (fun t : ℝ => g (q + t • e)) =ᶠ[𝓝 0] fun _ => 0 := (c.eventually (kc.isClosed.isOpen_compl.mem_nhds hq)).mono fun t ht => z _ ht
    exact (hasDerivAt_const (0 : ℝ) (0 : X)).congr_of_eventuallyEq this

/-- **Adding up by parts.** One slope goes from the state to the other factor, and the sign changes. -/
theorem parts [CompleteSpace W] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {e : ι → ℝ} {g g' : (ι → ℝ) → ℂ} {Φ Φ' : (ι → ℝ) → W}
    (cg : ContinuousOn g U) (cg' : ContinuousOn g' U) (cΦ : ContinuousOn Φ U) (cΦ' : ContinuousOn Φ' U) (z : ∀ q ∉ k, g q = 0) (z' : ∀ q ∉ k, g' q = 0)
    (dg : SlopeOn U e g g') (dΦ : SlopeOn U e Φ Φ') : ∫ q, (g' q • Φ q + g q • Φ' q) = 0 := by
  have a : ∀ q ∉ k, g q • Φ q = 0 := fun q hq => by rw [z q hq, zero_smul]
  have b : ∀ q ∉ k, g' q • Φ q + g q • Φ' q = 0 := fun q hq => by rw [z q hq, z' q hq, zero_smul, zero_smul, add_zero]
  refine no_slope (e := e) kc (glue Uo kc kU (cg.smul cΦ) a) (glue Uo kc kU ((cg'.smul cΦ).add (cg.smul cΦ')) b) a b (slope_all kc kU a b fun q hq => ?_)
  have := (dg q hq).smul (dΦ q hq)
  simp only [zero_smul, add_zero] at this
  exact this.congr_deriv (add_comm _ _)

/-- The slope of a smooth real coefficient along an axis. -/
theorem slope_real [DecidableEq ι] {U : Set (ι → ℝ)} (Uo : IsOpen U) {c : (ι → ℝ) → ℝ} (sc : ContDiffOn ℝ 1 c U) (i : ι) : SlopeOn U (along i) (fun q => (c q : ℂ)) fun q => ((fderiv ℝ c q (along i) : ℝ) : ℂ) := fun q hq => by
  have d : HasFDerivAt c (fderiv ℝ c q) (q + (0 : ℝ) • along i) := by
    rw [zero_smul, add_zero]
    exact ((sc.contDiffAt (Uo.mem_nhds hq)).differentiableAt le_rfl).hasFDerivAt
  have l : HasDerivAt (fun t : ℝ => q + t • along i) (along i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (along i)).const_add q
  exact (d.comp_hasDerivAt 0 l).ofReal_comp

/-- The slope of a smooth real coefficient along an axis is continuous. -/
theorem slope_cont [DecidableEq ι] {U : Set (ι → ℝ)} (Uo : IsOpen U) {c : (ι → ℝ) → ℝ} (sc : ContDiffOn ℝ 1 c U) (i : ι) : ContinuousOn (fun q => ((fderiv ℝ c q (along i) : ℝ) : ℂ)) U :=
  Complex.continuous_ofReal.comp_continuousOn ((sc.continuousOn_fderiv_of_isOpen Uo le_rfl).clm_apply continuousOn_const)

/-- The slope of a coefficient with `n + 1` orders has `n` orders. -/
theorem slope_order [DecidableEq ι] {U : Set (ι → ℝ)} (Uo : IsOpen U) {c : (ι → ℝ) → ℝ} {n : ℕ} (sc : ContDiffOn ℝ (n + 1 : ℕ) c U) (i : ι) : ContDiffOn ℝ n (fun q => fderiv ℝ c q (along i)) U :=
  (sc.fderiv_of_isOpen Uo (by norm_cast)).clm_apply contDiffOn_const

omit [Fintype ι] in
/-- The product rule for a wave and a real coefficient. -/
theorem slope_mul {U : Set (ι → ℝ)} {e : ι → ℝ} {f f' c c' : (ι → ℝ) → ℂ} (df : SlopeOn U e f f') (dc : SlopeOn U e c c') : SlopeOn U e (fun q => f q * c q) fun q => f' q * c q + f q * c' q := fun q hq => by
  have := (df q hq).mul (dc q hq)
  simp only [zero_smul, add_zero] at this
  exact this

/-- **What the coefficients have to satisfy on `U`.** `G` is the metric, `b` the shift, `a` the factors of the single slopes, `r` and `d` the terms without a slope, `V` the potential and `h` the energy of the content. -/
structure Fit (U : Set (ι → ℝ)) (G : (ι → ℝ) → ι → ι → ℝ) (b a : (ι → ℝ) → ι → ℝ) (r d V : (ι → ℝ) → ℝ) (h : (ι → ℝ) → W →L[ℂ] W) : Prop where
  metric : ∀ i j, ContDiffOn ℝ 2 (fun q => G q i j) U
  even : ∀ q ∈ U, ∀ i j, G q i j = G q j i
  shift : ∀ i, ContDiffOn ℝ 1 (fun q => b q i) U
  single : ∀ i, ContDiffOn ℝ 1 (fun q => a q i) U
  rest : ContinuousOn r U
  loss : ContinuousOn d U
  V : ContinuousOn V U
  energy : ContinuousOn h U

/-- **The equation without time in its usual form, on the set `U`.** The state `Ψ` has the slopes `Ψ₁ i` and `Ψ₂ i j`, and at every point of `U`

`K⁻² ∑ G ∂∂Ψ + 2 i K⁻¹ ∑ b ∂Ψ + K⁻² ∑ a ∂Ψ + (K⁻² r + i K⁻¹ d) Ψ = V Ψ + 2 K⁻¹ h Ψ`. -/
structure Solves [DecidableEq ι] (U : Set (ι → ℝ)) (K : ℝ) (G : (ι → ℝ) → ι → ι → ℝ) (b a : (ι → ℝ) → ι → ℝ) (r d V : (ι → ℝ) → ℝ) (h : (ι → ℝ) → W →L[ℂ] W)
    (Ψ : (ι → ℝ) → W) (Ψ₁ : ι → (ι → ℝ) → W) (Ψ₂ : ι → ι → (ι → ℝ) → W) : Prop where
  cont : ContinuousOn Ψ U
  cont₁ : ∀ i, ContinuousOn (Ψ₁ i) U
  cont₂ : ∀ i j, ContinuousOn (Ψ₂ i j) U
  slope : ∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)
  slope₁ : ∀ i j, SlopeOn U (along j) (Ψ₁ i) (Ψ₂ i j)
  equation : ∀ q ∈ U, (K : ℂ)⁻¹ ^ 2 • ∑ i, ∑ j, (G q i j : ℂ) • Ψ₂ i j q + (2 * Complex.I * (K : ℂ)⁻¹) • ∑ i, (b q i : ℂ) • Ψ₁ i q + (K : ℂ)⁻¹ ^ 2 • ∑ i, (a q i : ℂ) • Ψ₁ i q
      + ((K : ℂ)⁻¹ ^ 2 * (r q : ℂ) + Complex.I * (K : ℂ)⁻¹ * (d q : ℂ)) • Ψ q = (V q : ℂ) • Ψ q + (2 * (K : ℂ)⁻¹) • h q (Ψ q)

/-- **The law in the weak form that belongs to the usual equation.** The slopes of the coefficients come from adding up by parts. -/
noncomputable def weak [DecidableEq ι] (G : (ι → ℝ) → ι → ι → ℝ) (b a : (ι → ℝ) → ι → ℝ) (r d V : (ι → ℝ) → ℝ) (h : (ι → ℝ) → W →L[ℂ] W) : Law ι W where
  metric := G
  shift := b
  V := V
  first q j := 2 * ∑ i, fderiv ℝ (fun p => G p i j) q (along i) - a q j
  fade q := ∑ i, fderiv ℝ (fun p => b p i) q (along i) - d q / 2
  tail q := ∑ i, ∑ j, fderiv ℝ (fun p => fderiv ℝ (fun p' => G p' i j) p (along j)) q (along i) - ∑ i, fderiv ℝ (fun p => a p i) q (along i) + r q
  energy := h

/-- The weak form of the terms with two slopes and of the terms with one slope, sorted. `D j i j'` is the slope of `G i j'` along `j`. -/
theorem gather {g D₂ f₂ : ι → ι → ℂ} {D : ι → ι → ι → ℂ} {a a' f₁ : ι → ℂ} {r f : ℂ} (sg : ∀ i j, g i j = g j i) (sD : ∀ l i j, D l i j = D l j i) :
    ∑ i, ∑ j, g i j * f₂ i j + ∑ j, (2 * ∑ i, D i i j - a j) * f₁ j + (∑ i, ∑ j, D₂ i j - ∑ i, a' i + r) * f
      = ∑ i, ∑ j, ((f₂ j i * g i j + f₁ j * D i i j) + (f₁ i * D j i j + f * D₂ i j)) - ∑ i, (f₁ i * a i + f * a' i) + r * f := by
  have e1 : ∑ i, ∑ j, f₂ j i * g i j = ∑ i, ∑ j, g i j * f₂ i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sg j i, mul_comm]
  have e2 : ∑ i, ∑ j, f₁ j * D i i j = ∑ j, (∑ i, D i i j) * f₁ j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e3 : ∑ i, ∑ j, f₁ i * D j i j = ∑ j, (∑ i, D i i j) * f₁ j :=
    Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by rw [sD j i j, mul_comm]
  have e4 : ∑ i, ∑ j, f * D₂ i j = (∑ i, ∑ j, D₂ i j) * f := by simp only [← Finset.mul_sum]; ring
  have e5 : ∑ j, (2 * ∑ i, D i i j - a j) * f₁ j = 2 * ∑ j, (∑ i, D i i j) * f₁ j - ∑ i, f₁ i * a i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e6 : ∑ i, f * a' i = (∑ i, a' i) * f := by rw [← Finset.mul_sum, mul_comm]
  simp only [Finset.sum_add_distrib, e1, e2, e3, e4, e5, e6]
  ring

/-- **The difference of the two forms is a sum of slopes.** This holds at each point where the usual equation holds. -/
theorem point {κ f r d V : ℂ} {g w : ι → ι → ℂ} {a b u v : ι → ℂ} {x y : W} {x₁ : ι → W} {x₂ : ι → ι → W}
    (eq : κ ^ 2 • ∑ i, ∑ j, g i j • x₂ i j + (2 * Complex.I * κ) • ∑ i, b i • x₁ i + κ ^ 2 • ∑ i, a i • x₁ i + (κ ^ 2 * r + Complex.I * κ * d) • x = V • x + (2 * κ) • y) :
    (κ ^ 2 * (∑ i, ∑ j, w i j - ∑ i, u i + r * f) - 2 * Complex.I * κ * (∑ i, v i - d / 2 * f) - V * f) • x - (2 * κ) • f • y
      = κ ^ 2 • ∑ i, ∑ j, (w i j • x - (f * g i j) • x₂ i j) - κ ^ 2 • ∑ i, (u i • x + (f * a i) • x₁ i) - (2 * Complex.I * κ) • ∑ i, (v i • x + (f * b i) • x₁ i) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul, mul_smul f, ← Finset.smul_sum]
  have e := congrArg (fun z => f • z) (sub_eq_zero.mpr eq)
  simp only [smul_zero] at e
  rw [← sub_eq_zero, ← e]
  module

section
variable [DecidableEq ι] [CompleteSpace W] {U k : Set (ι → ℝ)} {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} {Ψ₂ : ι → ι → (ι → ℝ) → W}

/-- A term with one slope, by parts. -/
theorem one (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) (t : Test k f f₁ f₂) (cΨ : ContinuousOn Ψ U) (cΨ₁ : ∀ i, ContinuousOn (Ψ₁ i) U) (sΨ : ∀ i, SlopeOn U (along i) Ψ (Ψ₁ i))
    {c : (ι → ℝ) → ℝ} (sc : ContDiffOn ℝ 1 c U) (i : ι) : Integrable (fun q => (f₁ i q * c q + f q * (fderiv ℝ c q (along i) : ℝ)) • Ψ q + (f q * c q) • Ψ₁ i q) ∧
      ∫ q, ((f₁ i q * c q + f q * (fderiv ℝ c q (along i) : ℝ)) • Ψ q + (f q * c q) • Ψ₁ i q) = 0 := by
  have cc : ContinuousOn (fun q => (c q : ℂ)) U := Complex.continuous_ofReal.comp_continuousOn sc.continuousOn
  have c1 : ContinuousOn (fun q => f q * (c q : ℂ)) U := t.cont.continuousOn.mul cc
  have c2 : ContinuousOn (fun q => f₁ i q * (c q : ℂ) + f q * ((fderiv ℝ c q (along i) : ℝ) : ℂ)) U := ((t.cont₁ i).continuousOn.mul cc).add (t.cont.continuousOn.mul (slope_cont Uo sc i))
  refine ⟨?_, parts Uo kc kU c1 c2 cΨ (cΨ₁ i) (fun q hq => by simp [t.zero q hq]) (fun q hq => by simp [t.zero q hq, t.zero₁ i q hq]) (slope_mul (fun q _ => t.slope i q) (slope_real Uo sc i)) (sΨ i)⟩
  have z : ∀ q ∉ k, (f₁ i q * (c q : ℂ) + f q * ((fderiv ℝ c q (along i) : ℝ) : ℂ)) • Ψ q + (f q * (c q : ℂ)) • Ψ₁ i q = 0 := fun q hq => by simp [t.zero q hq, t.zero₁ i q hq]
  exact (glue Uo kc kU ((c2.smul cΨ).add (c1.smul (cΨ₁ i))) z).integrable_of_hasCompactSupport (HasCompactSupport.intro kc z)

/-- A term with two slopes, by parts twice. -/
theorem two (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) (t : Test k f f₁ f₂) (cΨ : ContinuousOn Ψ U) (cΨ₁ : ∀ i, ContinuousOn (Ψ₁ i) U) (cΨ₂ : ∀ i j, ContinuousOn (Ψ₂ i j) U)
    (sΨ : ∀ i, SlopeOn U (along i) Ψ (Ψ₁ i)) (sΨ₁ : ∀ i j, SlopeOn U (along j) (Ψ₁ i) (Ψ₂ i j)) {c : (ι → ℝ) → ℝ} (sc : ContDiffOn ℝ 2 c U) (i j : ι) :
    Integrable (fun q => ((f₂ j i q * c q + f₁ j q * (fderiv ℝ c q (along i) : ℝ)) + (f₁ i q * (fderiv ℝ c q (along j) : ℝ) + f q * (fderiv ℝ (fun p => fderiv ℝ c p (along j)) q (along i) : ℝ))) • Ψ q - (f q * c q) • Ψ₂ i j q) ∧
      ∫ q, (((f₂ j i q * c q + f₁ j q * (fderiv ℝ c q (along i) : ℝ)) + (f₁ i q * (fderiv ℝ c q (along j) : ℝ) + f q * (fderiv ℝ (fun p => fderiv ℝ c p (along j)) q (along i) : ℝ))) • Ψ q - (f q * c q) • Ψ₂ i j q) = 0 := by
  have sc1 : ContDiffOn ℝ 1 c U := sc.of_le one_le_two
  have sc' : ContDiffOn ℝ 1 (fun p => fderiv ℝ c p (along j)) U := slope_order (n := 1) Uo sc j
  have cc : ContinuousOn (fun q => (c q : ℂ)) U := Complex.continuous_ofReal.comp_continuousOn sc.continuousOn
  have c1 : ContinuousOn (fun q => f q * (c q : ℂ)) U := t.cont.continuousOn.mul cc
  have c2 : ContinuousOn (fun q => f₁ j q * (c q : ℂ) + f q * ((fderiv ℝ c q (along j) : ℝ) : ℂ)) U := ((t.cont₁ j).continuousOn.mul cc).add (t.cont.continuousOn.mul (slope_cont Uo sc1 j))
  have c3 : ContinuousOn (fun q => (f₂ j i q * (c q : ℂ) + f₁ j q * ((fderiv ℝ c q (along i) : ℝ) : ℂ)) + (f₁ i q * ((fderiv ℝ c q (along j) : ℝ) : ℂ) + f q * ((fderiv ℝ (fun p => fderiv ℝ c p (along j)) q (along i) : ℝ) : ℂ))) U :=
    (((t.cont₂ j i).continuousOn.mul cc).add ((t.cont₁ j).continuousOn.mul (slope_cont Uo sc1 i))).add (((t.cont₁ i).continuousOn.mul (slope_cont Uo sc1 j)).add (t.cont.continuousOn.mul (slope_cont Uo sc' i)))
  have s1 := slope_mul (fun q _ => t.slope j q) (slope_real Uo sc1 j)
  have s2 : SlopeOn U (along i) (fun q => f₁ j q * (c q : ℂ) + f q * ((fderiv ℝ c q (along j) : ℝ) : ℂ)) _ := fun q hq =>
    (slope_mul (fun q _ => t.slope₁ j i q) (slope_real Uo sc1 i) q hq).add (slope_mul (fun q _ => t.slope i q) (slope_real Uo sc' i) q hq)
  have z1 : ∀ q ∉ k, f q * (c q : ℂ) = 0 := fun q hq => by simp [t.zero q hq]
  have z2 : ∀ q ∉ k, f₁ j q * (c q : ℂ) + f q * ((fderiv ℝ c q (along j) : ℝ) : ℂ) = 0 := fun q hq => by simp [t.zero q hq, t.zero₁ j q hq]
  have z3 : ∀ q ∉ k, (f₂ j i q * (c q : ℂ) + f₁ j q * ((fderiv ℝ c q (along i) : ℝ) : ℂ)) + (f₁ i q * ((fderiv ℝ c q (along j) : ℝ) : ℂ) + f q * ((fderiv ℝ (fun p => fderiv ℝ c p (along j)) q (along i) : ℝ) : ℂ)) = 0 := fun q hq => by
    simp [t.zero q hq, t.zero₁ i q hq, t.zero₁ j q hq, t.zero₂ j i q hq]
  have p1 := parts Uo kc kU c1 c2 (cΨ₁ i) (cΨ₂ i j) z1 z2 s1 (sΨ₁ i j)
  have p2 := parts Uo kc kU c2 c3 cΨ (cΨ₁ i) z2 z3 s2 (sΨ i)
  have small : ∀ {g : (ι → ℝ) → W}, ContinuousOn g U → (∀ q ∉ k, g q = 0) → Integrable g := fun cg z => (glue Uo kc kU cg z).integrable_of_hasCompactSupport (HasCompactSupport.intro kc z)
  have i1 := small ((c2.smul (cΨ₁ i)).add (c1.smul (cΨ₂ i j))) fun q hq => by rw [z1 q hq, z2 q hq, zero_smul, zero_smul, add_zero]
  have i2 := small ((c3.smul cΨ).add (c2.smul (cΨ₁ i))) fun q hq => by rw [z2 q hq, z3 q hq, zero_smul, zero_smul, add_zero]
  refine ⟨small ((c3.smul cΨ).sub (c1.smul (cΨ₂ i j))) fun q hq => by rw [z1 q hq, z3 q hq, zero_smul, zero_smul, sub_zero], ?_⟩
  have := integral_sub i2 i1
  rw [p1, p2, sub_zero] at this
  rw [← this]
  exact integral_congr_ae (Filter.Eventually.of_forall fun q => by beta_reduce; abel)
end

/-- Continuous coefficients give a weak form that can be added up. -/
theorem turn_cont [DecidableEq ι] {U k : Set (ι → ℝ)} {L : Law ι W} (cG : ∀ i j, ContinuousOn (fun q => L.metric q i j) U) (cb : ∀ i, ContinuousOn (fun q => L.shift q i) U) (cV : ContinuousOn L.V U)
    (c1 : ∀ i, ContinuousOn (fun q => L.first q i) U) (cf : ContinuousOn L.fade U) (ct : ContinuousOn L.tail U) (K : ℝ) {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) : ContinuousOn (turn L K f f₁ f₂) U := by
  have o : ∀ {c : (ι → ℝ) → ℝ}, ContinuousOn c U → ContinuousOn (fun q => (c q : ℂ)) U := fun cc => Complex.continuous_ofReal.comp_continuousOn cc
  have f0 := t.cont.continuousOn (s := U)
  have g1 := fun i => (t.cont₁ i).continuousOn (s := U)
  have g2 := fun i j => (t.cont₂ i j).continuousOn (s := U)
  unfold turn
  exact ((continuousOn_const.mul (((continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => (o (cG i j)).mul (g2 i j)).add (continuousOn_finset_sum _ fun i _ => (o (c1 i)).mul (g1 i))).add ((o ct).mul f0))).sub
    (continuousOn_const.mul ((continuousOn_finset_sum _ fun i _ => (o (cb i)).mul (g1 i)).add ((o cf).mul f0)))).sub ((o cV).mul f0)

/-- The coefficients of the weak law are continuous. -/
theorem weak_turn [DecidableEq ι] {U k : Set (ι → ℝ)} (Uo : IsOpen U) {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fit : Fit U G b a r d V h)
    (K : ℝ) {f : (ι → ℝ) → ℂ} {f₁ : ι → (ι → ℝ) → ℂ} {f₂ : ι → ι → (ι → ℝ) → ℂ} (t : Test k f f₁ f₂) : ContinuousOn (turn (weak G b a r d V h) K f f₁ f₂) U := by
  have s : ∀ {c : (ι → ℝ) → ℝ}, ContDiffOn ℝ 1 c U → ∀ i, ContinuousOn (fun q => fderiv ℝ c q (along i)) U := fun sc i => (sc.continuousOn_fderiv_of_isOpen Uo le_rfl).clm_apply continuousOn_const
  refine turn_cont (fun i j => (fit.metric i j).continuousOn) (fun i => (fit.shift i).continuousOn) fit.V (fun j => ?_) ?_ ?_ K t
  · exact (continuousOn_const.mul (continuousOn_finset_sum _ fun i _ => s ((fit.metric i j).of_le one_le_two) i)).sub (fit.single j).continuousOn
  · exact (continuousOn_finset_sum _ fun i _ => s (fit.shift i) i).sub (fit.loss.div_const 2)
  · exact ((continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => s (slope_order (n := 1) Uo (fit.metric i j) j) i).sub (continuousOn_finset_sum _ fun i _ => s (fit.single i) i)).add fit.rest

/-- The weak law at one point of `U`, sorted by what comes from which term. -/
theorem weak_sorted [DecidableEq ι] {U : Set (ι → ℝ)} (Uo : IsOpen U) {G : (ι → ℝ) → ι → ι → ℝ} (even : ∀ q ∈ U, ∀ i j, G q i j = G q j i) (b a : (ι → ℝ) → ι → ℝ) (r d V : (ι → ℝ) → ℝ) (h : (ι → ℝ) → W →L[ℂ] W)
    (K : ℝ) (f : (ι → ℝ) → ℂ) (f₁ : ι → (ι → ℝ) → ℂ) (f₂ : ι → ι → (ι → ℝ) → ℂ) {q : ι → ℝ} (hq : q ∈ U) : turn (weak G b a r d V h) K f f₁ f₂ q =
      (K : ℂ)⁻¹ ^ 2 * (∑ i, ∑ j, ((f₂ j i q * G q i j + f₁ j q * (fderiv ℝ (fun p => G p i j) q (along i) : ℝ)) + (f₁ i q * (fderiv ℝ (fun p => G p i j) q (along j) : ℝ) + f q * (fderiv ℝ (fun p => fderiv ℝ (fun p' => G p' i j) p (along j)) q (along i) : ℝ)))
          - ∑ i, (f₁ i q * a q i + f q * (fderiv ℝ (fun p => a p i) q (along i) : ℝ)) + r q * f q)
        - 2 * Complex.I * (K : ℂ)⁻¹ * (∑ i, (f₁ i q * b q i + f q * (fderiv ℝ (fun p => b p i) q (along i) : ℝ)) - d q / 2 * f q) - V q * f q := by
  have sD : ∀ l i j, fderiv ℝ (fun p => G p i j) q (along l) = fderiv ℝ (fun p => G p j i) q (along l) := fun l i j => by
    have : (fun p => G p i j) =ᶠ[𝓝 q] fun p => G p j i := Filter.eventuallyEq_of_mem (Uo.mem_nhds hq) fun p hp => even p hp i j
    rw [this.fderiv_eq]
  have g := gather (g := fun i j => (G q i j : ℂ)) (D₂ := fun i j => ((fderiv ℝ (fun p => fderiv ℝ (fun p' => G p' i j) p (along j)) q (along i) : ℝ) : ℂ)) (f₂ := fun i j => f₂ i j q)
    (D := fun l i j => ((fderiv ℝ (fun p => G p i j) q (along l) : ℝ) : ℂ)) (a := fun i => (a q i : ℂ)) (a' := fun i => ((fderiv ℝ (fun p => a p i) q (along i) : ℝ) : ℂ)) (f₁ := fun i => f₁ i q) (r := (r q : ℂ)) (f := f q)
    (fun i j => congrArg _ (even q hq i j)) fun l i j => congrArg _ (sD l i j)
  have s : ∑ i, (b q i : ℂ) * f₁ i q + (∑ i, ((fderiv ℝ (fun p => b p i) q (along i) : ℝ) : ℂ) - d q / 2) * f q = ∑ i, (f₁ i q * b q i + f q * (fderiv ℝ (fun p => b p i) q (along i) : ℝ)) - d q / 2 * f q := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm (f₁ _ q)]
    ring
  simp only [turn, weak]
  push_cast
  rw [g, s]

/-- **The usual equation gives the weak one.** Let the state `Ψ` solve the usual equation on the open set `U`. Then it obeys the weak equation in every compact part `k` of `U`, with the law `weak`. Nothing is asked of the state or of the coefficients outside `U`. -/
theorem strong_weak [DecidableEq ι] [CompleteSpace W] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {K : ℝ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W}
    (fit : Fit U G b a r d V h) {Ψ : (ι → ℝ) → W} {Ψ₁ : ι → (ι → ℝ) → W} {Ψ₂ : ι → ι → (ι → ℝ) → W} (so : Solves U K G b a r d V h Ψ Ψ₁ Ψ₂) : Obeys (weak G b a r d V h) K k Ψ := by
  intro f f₁ f₂ t
  have small : ∀ {g : (ι → ℝ) → W}, ContinuousOn g U → (∀ q ∉ k, g q = 0) → Integrable g := fun cg z => (glue Uo kc kU cg z).integrable_of_hasCompactSupport (HasCompactSupport.intro kc z)
  have tw := fun i j => two Uo kc kU t so.cont so.cont₁ so.cont₂ so.slope so.slope₁ (fit.metric i j) i j
  have oa := fun i => one Uo kc kU t so.cont so.cont₁ so.slope (fit.single i) i
  have ob := fun i => one Uo kc kU t so.cont so.cont₁ so.slope (fit.shift i) i
  have out : ∀ q ∉ k, turn (weak G b a r d V h) K f f₁ f₂ q = 0 := fun q hq => by simp [turn, t.zero q hq, t.zero₁ _ q hq, t.zero₂ _ _ q hq]
  have i1 := small ((weak_turn Uo fit K t).smul so.cont) fun q hq => by rw [out q hq, zero_smul]
  have i2 := (small (t.cont.continuousOn.smul (fit.energy.clm_apply so.cont)) fun q hq => by rw [t.zero q hq, zero_smul]).smul (2 * (K : ℂ)⁻¹)
  have S1 := integrable_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => (tw i j).1
  have S2 := integrable_finset_sum Finset.univ fun i _ => (oa i).1
  have S3 := integrable_finset_sum Finset.univ fun i _ => (ob i).1
  have z1 := integral_finset_sum Finset.univ fun i _ => integrable_finset_sum Finset.univ fun j _ => (tw i j).1
  have z2 := integral_finset_sum Finset.univ fun i _ => (oa i).1
  have z3 := integral_finset_sum Finset.univ fun i _ => (ob i).1
  simp only [integral_finset_sum Finset.univ fun j _ => (tw _ j).1, (tw _ _).2, (oa _).2, (ob _).2, Finset.sum_const_zero] at z1 z2 z3
  rw [← integral_smul, ← sub_eq_zero]
  refine (integral_sub i1 i2).symm.trans ?_
  have all := integral_sub ((S1.smul ((K : ℂ)⁻¹ ^ 2)).sub (S2.smul ((K : ℂ)⁻¹ ^ 2))) (S3.smul (2 * Complex.I * (K : ℂ)⁻¹))
  have all' := integral_sub (S1.smul ((K : ℂ)⁻¹ ^ 2)) (S2.smul ((K : ℂ)⁻¹ ^ 2))
  simp only [Pi.smul_apply, Pi.sub_apply, integral_smul, z1, z2, z3, smul_zero, sub_zero] at all all'
  rw [all'] at all
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) all
  by_cases hq : q ∈ k
  · have := point (f := f q) (w := fun i j => (f₂ j i q * G q i j + f₁ j q * (fderiv ℝ (fun p => G p i j) q (along i) : ℝ)) + (f₁ i q * (fderiv ℝ (fun p => G p i j) q (along j) : ℝ) + f q * (fderiv ℝ (fun p => fderiv ℝ (fun p' => G p' i j) p (along j)) q (along i) : ℝ)))
      (u := fun i => f₁ i q * a q i + f q * (fderiv ℝ (fun p => a p i) q (along i) : ℝ)) (v := fun i => f₁ i q * b q i + f q * (fderiv ℝ (fun p => b p i) q (along i) : ℝ)) (so.equation q (kU hq))
    rw [← weak_sorted Uo fit.even b a r d V h K f f₁ f₂ (kU hq)] at this
    exact this
  · simp [out q hq, t.zero q hq, t.zero₁ _ q hq, t.zero₂ _ _ q hq]

/-! ### Part B. Only the set `k` counts -/

/-- **Only the set `k` counts.** If two laws are the same in `k`, and two states are the same in `k`, then the first state obeys the first law in `k` exactly if the second obeys the second. -/
theorem obeys_same [DecidableEq ι] {L L' : Law ι W} {k : Set (ι → ℝ)} {Ψ Ψ' : (ι → ℝ) → W} (metric : ∀ q ∈ k, L.metric q = L'.metric q) (shift : ∀ q ∈ k, L.shift q = L'.shift q) (V : ∀ q ∈ k, L.V q = L'.V q)
    (first : ∀ q ∈ k, L.first q = L'.first q) (fade : ∀ q ∈ k, L.fade q = L'.fade q) (tail : ∀ q ∈ k, L.tail q = L'.tail q) (energy : ∀ q ∈ k, L.energy q = L'.energy q) (state : ∀ q ∈ k, Ψ q = Ψ' q) (K : ℝ) :
    Obeys L K k Ψ ↔ Obeys L' K k Ψ' := by
  refine forall_congr' fun f => forall_congr' fun f₁ => forall_congr' fun f₂ => forall_congr' fun t => ?_
  have l : ∀ q, turn L K f f₁ f₂ q • Ψ q = turn L' K f f₁ f₂ q • Ψ' q := fun q => by
    by_cases hq : q ∈ k
    · simp only [turn, metric q hq, shift q hq, V q hq, first q hq, fade q hq, tail q hq, state q hq]
    · simp [turn, t.zero q hq, t.zero₁ _ q hq, t.zero₂ _ _ q hq]
  have r : ∀ q, f q • L.energy q (Ψ q) = f q • L'.energy q (Ψ' q) := fun q => by
    by_cases hq : q ∈ k
    · rw [energy q hq, state q hq]
    · rw [t.zero q hq, zero_smul, zero_smul]
  simp only [l, r]

/-! ### Part C. A cut for a compact set in an open set -/

/-- The power `n + 2` of the positive part of a number has a slope everywhere. -/
theorem power_slope (n : ℕ) (t : ℝ) : HasDerivAt (fun t : ℝ => max t 0 ^ (n + 2)) ((n + 2 : ℝ) * max t 0 ^ (n + 1)) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have e : (fun t : ℝ => max t 0 ^ (n + 2)) =ᶠ[𝓝 t] fun _ => 0 := Filter.eventuallyEq_of_mem (Iio_mem_nhds h) fun u hu => by
      show max u 0 ^ (n + 2) = 0
      rw [max_eq_right (le_of_lt hu), zero_pow (by omega)]
    rw [max_eq_right h.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
  · rw [hasDerivAt_iff_tendsto_slope_zero, max_self, zero_pow (by omega : n + 1 ≠ 0), mul_zero]
    have c : Continuous fun t : ℝ => max t 0 ^ (n + 1) := by fun_prop
    have l := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [max_self, zero_pow (by omega)] at l
    refine l.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun u hu => ?_)
    have u0 : u ≠ 0 := hu
    simp only [zero_add, smul_eq_mul]
    rw [zero_pow (by omega : n + 2 ≠ 0), sub_zero]
    rcases le_total u 0 with hu' | hu'
    · rw [max_eq_right hu', zero_pow (by omega), zero_pow (by omega), mul_zero]
    · rw [max_eq_left hu', pow_succ' u (n + 1), inv_mul_cancel_left₀ u0]
  · have e : (fun t : ℝ => max t 0 ^ (n + 2)) =ᶠ[𝓝 t] fun t => t ^ (n + 2) := Filter.eventuallyEq_of_mem (Ioi_mem_nhds h) fun u hu => by
      show max u 0 ^ (n + 2) = u ^ (n + 2)
      rw [max_eq_left (le_of_lt hu)]
    rw [max_eq_left h.le]
    have d := hasDerivAt_pow (n + 2) t
    push_cast at d
    exact d.congr_of_eventuallyEq e

/-- The power `m + 1` of the positive part of a number is smooth of order `m`. -/
theorem power (m : ℕ) : ContDiff ℝ m fun t : ℝ => max t 0 ^ (m + 1) := by
  induction m with
  | zero => exact contDiff_zero.mpr (by fun_prop)
  | succ n ih =>
    have e : deriv (fun t : ℝ => max t 0 ^ (n + 1 + 1)) = fun t => (n + 2 : ℝ) * max t 0 ^ (n + 1) := funext fun t => (power_slope n t).deriv
    push_cast
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (power_slope n t).differentiableAt, fun h => absurd h (by simp), ?_⟩
    rw [e]
    exact contDiff_const.mul ih

/-- A smooth function that is positive in a box with the middle `c` and zero outside. -/
noncomputable def box (m : ℕ) (c : ι → ℝ) (ε : ℝ) (q : ι → ℝ) : ℝ := ∏ i, max (q i - c i + ε) 0 ^ (m + 1) * max (c i + ε - q i) 0 ^ (m + 1)

/-- The box function is smooth of order `m`. -/
theorem box_smooth (m : ℕ) (c : ι → ℝ) (ε : ℝ) : ContDiff ℝ m (box m c ε) := by
  refine contDiff_prod fun i _ => ?_
  have p : ContDiff ℝ m fun q : ι → ℝ => q i := contDiff_apply ℝ ℝ i
  exact ((power m).comp ((p.sub contDiff_const).add contDiff_const)).mul ((power m).comp (contDiff_const.sub p))

/-- The box function is never negative. -/
theorem box_nonneg (m : ℕ) (c : ι → ℝ) (ε : ℝ) (q : ι → ℝ) : 0 ≤ box m c ε q := Finset.prod_nonneg fun _ _ => by positivity

/-- The box function is positive in the box. -/
theorem box_pos (m : ℕ) {c q : ι → ℝ} {ε : ℝ} (h : q ∈ Metric.ball c ε) : 0 < box m c ε q := by
  refine Finset.prod_pos fun i _ => ?_
  have a := abs_lt.mp ((Real.dist_eq _ _) ▸ (dist_le_pi_dist q c i).trans_lt (Metric.mem_ball.mp h))
  exact mul_pos (pow_pos (lt_max_of_lt_left (by linarith [a.1])) _) (pow_pos (lt_max_of_lt_left (by linarith [a.2])) _)

/-- The box function is zero outside the closed box. -/
theorem box_zero (m : ℕ) {c q : ι → ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (h : q ∉ Metric.closedBall c ε) : box m c ε q = 0 := by
  rw [Metric.mem_closedBall, dist_pi_le_iff ε0] at h
  push_neg at h
  obtain ⟨i, hi⟩ := h
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [Real.dist_eq, lt_abs] at hi
  rcases hi with hi | hi
  · rw [max_eq_right (by linarith : c i + ε - q i ≤ 0), zero_pow (by omega), mul_zero]
  · rw [max_eq_right (by linarith : q i - c i + ε ≤ 0), zero_pow (by omega), zero_mul]

/-- **A cut.** For a compact set `k` in an open set `U` there is a function with any wanted number of orders that is one on `k` and zero outside a compact part `k'` of `U`. -/
theorem cut {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) (m : ℕ) :
    ∃ χ : (ι → ℝ) → ℝ, ∃ k' : Set (ι → ℝ), ContDiff ℝ m χ ∧ (∀ q ∈ k, χ q = 1) ∧ IsCompact k' ∧ k' ⊆ U ∧ ∀ q ∉ k', χ q = 0 := by
  have near : ∀ c : ι → ℝ, ∃ ε : ℝ, 0 < ε ∧ (c ∈ k → Metric.closedBall c ε ⊆ U) := fun c => by
    by_cases hc : c ∈ k
    · obtain ⟨ε, ε0, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Uo.mem_nhds (kU hc))
      exact ⟨ε, ε0, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hc⟩
  choose ε ε0 inside using near
  obtain ⟨t, tk, cover⟩ := kc.elim_nhds_subcover (fun c => Metric.ball c (ε c)) fun c _ => Metric.ball_mem_nhds c (ε0 c)
  obtain ⟨S, hS⟩ : ∃ S : (ι → ℝ) → ℝ, S = fun q => ∑ c ∈ t, box m c (ε c) q := ⟨_, rfl⟩
  have sS : ContDiff ℝ m S := by rw [hS]; exact ContDiff.sum fun c _ => box_smooth m c (ε c)
  have S0 : ∀ q, 0 ≤ S q := fun q => by rw [hS]; exact Finset.sum_nonneg fun c _ => box_nonneg m c (ε c) q
  have Sk : ∀ q ∈ k, 0 < S q := fun q hq => by
    obtain ⟨c, ct, hc⟩ := mem_iUnion₂.mp (cover hq)
    rw [hS]
    exact Finset.sum_pos' (fun c _ => box_nonneg m c (ε c) q) ⟨c, ct, box_pos m hc⟩
  obtain ⟨δ, δ0, hδ⟩ := kc.exists_forall_le' sS.continuous.continuousOn Sk
  have sR : ContDiff ℝ m fun q => max (δ - S q) 0 ^ (m + 1) := (power m).comp (contDiff_const.sub sS)
  have pos : ∀ q, S q + max (δ - S q) 0 ^ (m + 1) ≠ 0 := fun q => by
    rcases lt_or_ge (S q) δ with h | h
    · exact (add_pos_of_nonneg_of_pos (S0 q) (pow_pos (lt_max_of_lt_left (sub_pos.mpr h)) _)).ne'
    · exact (add_pos_of_pos_of_nonneg (δ0.trans_le h) (by positivity)).ne'
  refine ⟨fun q => S q / (S q + max (δ - S q) 0 ^ (m + 1)), ⋃ c ∈ t, Metric.closedBall c (ε c), sS.div (sS.add sR) pos, fun q hq => ?_, t.isCompact_biUnion fun c _ => isCompact_closedBall c (ε c), iUnion₂_subset fun c ct => inside c (tk c ct), fun q hq => ?_⟩
  · show S q / (S q + max (δ - S q) 0 ^ (m + 1)) = 1
    rw [max_eq_right (sub_nonpos.mpr (hδ q hq)), zero_pow (by omega), add_zero, div_self (Sk q hq).ne']
  · have z : S q = 0 := by
      rw [hS]
      exact Finset.sum_eq_zero fun c ct => box_zero m (ε0 c).le fun h => hq (mem_iUnion₂.mpr ⟨c, ct, h⟩)
    show S q / (S q + max (δ - S q) 0 ^ (m + 1)) = 0
    rw [z, zero_div]

/-- **The cut makes a part smooth everywhere.** What has `l` orders on `U` has them everywhere after it is multiplied with the cut. -/
theorem cut_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U k' : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k') (kU : k' ⊆ U) {l m : ℕ} (lm : l ≤ m) {χ : (ι → ℝ) → ℝ} (sχ : ContDiff ℝ m χ) (z : ∀ q ∉ k', χ q = 0)
    {g : (ι → ℝ) → F} (sg : ContDiffOn ℝ l g U) : ContDiff ℝ l fun q => χ q • g q := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  by_cases hq : q ∈ k'
  · exact (sχ.contDiffAt.of_le (by exact_mod_cast lm)).smul (sg.contDiffAt (Uo.mem_nhds (kU hq)))
  · have e : (fun q => χ q • g q) =ᶠ[𝓝 q] fun _ => 0 := Filter.eventuallyEq_of_mem (kc.isClosed.isOpen_compl.mem_nhds hq) fun p hp => by
      show χ p • g p = 0
      rw [z p hp, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq e

/-- **Smooth on `U` is enough.** What has `m` orders on the open set `U` is, on the compact part `k`, the same as something that has `m` orders everywhere. -/
theorem extend {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {m : ℕ} {g : (ι → ℝ) → F} (sg : ContDiffOn ℝ m g U) : ∃ g' : (ι → ℝ) → F, ContDiff ℝ m g' ∧ ∀ q ∈ k, g' q = g q := by
  obtain ⟨χ, k', sχ, χ1, kc', kU', z⟩ := cut Uo kc kU m
  exact ⟨fun q => χ q • g q, cut_smooth Uo kc' kU' le_rfl sχ z sg, fun q hq => by simp only [χ1 q hq, one_smul]⟩

/-! ### Part D. Put together -/

/-- Everything in the law is smooth enough on `U`. The orders are those of `Law.Smooth`. -/
structure SmoothOn (U : Set (ι → ℝ)) (L : Law ι W) (n : ℕ) : Prop where
  metric : ∀ i j, ContDiffOn ℝ (n + 3 : ℕ) (fun q => L.metric q i j) U
  shift : ∀ i, ContDiffOn ℝ (n + 3 : ℕ) (fun q => L.shift q i) U
  V : ContDiffOn ℝ (n + 3 : ℕ) L.V U
  first : ∀ i, ContDiffOn ℝ (n + 1 : ℕ) (fun q => L.first q i) U
  fade : ContDiffOn ℝ (n + 1 : ℕ) L.fade U
  tail : ContDiffOn ℝ (n + 1 : ℕ) L.tail U
  energy : ContDiffOn ℝ (n + 1 : ℕ) L.energy U
  even : ∀ q ∈ U, ∀ i j, L.metric q i j = L.metric q j i

/-- The law with every part multiplied with the cut `χ`. -/
noncomputable def cutLaw (χ : (ι → ℝ) → ℝ) (L : Law ι W) : Law ι W where
  metric q i j := χ q • L.metric q i j
  shift q i := χ q • L.shift q i
  V q := χ q • L.V q
  first q i := χ q • L.first q i
  fade q := χ q • L.fade q
  tail q := χ q • L.tail q
  energy q := χ q • L.energy q

/-- **A law on `U` is as good as a law everywhere.** Let the law `L` be smooth on the open set `U`, and let `k` be a compact part of `U`. Then there is a law `L'` that is smooth everywhere and the same as `L` on `k`. If `L` has a self-adjoint energy on `U`, then `L'` has one everywhere. `L'` depends neither on a state nor on `K`. For every state that is continuous on `U` there is a state that is continuous everywhere, the same on `k`, and that obeys `L'` in `k` exactly if the first state obeys `L` in `k`, for every `K`. -/
theorem whole [DecidableEq ι] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {L : Law ι W} {n : ℕ} (s : SmoothOn U L n) :
    ∃ L' : Law ι W, L'.Smooth n
      ∧ (∀ q ∈ k, L'.metric q = L.metric q ∧ L'.shift q = L.shift q ∧ L'.V q = L.V q ∧ L'.first q = L.first q ∧ L'.fade q = L.fade q ∧ L'.tail q = L.tail q ∧ L'.energy q = L.energy q)
      ∧ ((∀ q ∈ U, ∀ x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) → ∀ q x y, ⟪L'.energy q x, y⟫_ℂ = ⟪x, L'.energy q y⟫_ℂ)
      ∧ ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → ∃ Ψ' : (ι → ℝ) → W, Continuous Ψ' ∧ (∀ q ∈ k, Ψ' q = Ψ q) ∧ ∀ K, Obeys L K k Ψ ↔ Obeys L' K k Ψ' := by
  obtain ⟨χ, k', sχ, χ1, kc', kU', z⟩ := cut Uo kc kU (n + 3)
  have sm : ∀ q ∈ k, (cutLaw χ L).metric q = L.metric q ∧ (cutLaw χ L).shift q = L.shift q ∧ (cutLaw χ L).V q = L.V q ∧ (cutLaw χ L).first q = L.first q ∧ (cutLaw χ L).fade q = L.fade q ∧ (cutLaw χ L).tail q = L.tail q ∧ (cutLaw χ L).energy q = L.energy q := fun q hq => by
    simp only [cutLaw, χ1 q hq, one_smul, and_self]
  refine ⟨cutLaw χ L, ?_, sm, fun self q x y => ?_, fun Ψ cΨ => ⟨fun q => χ q • Ψ q, ?_, fun q hq => by simp only [χ1 q hq, one_smul], fun K => ?_⟩⟩
  · exact
      { metric := fun i j => cut_smooth Uo kc' kU' le_rfl sχ z (s.metric i j)
        shift := fun i => cut_smooth Uo kc' kU' le_rfl sχ z (s.shift i)
        V := cut_smooth Uo kc' kU' le_rfl sχ z s.V
        first := fun i => cut_smooth Uo kc' kU' (by omega) sχ z (s.first i)
        fade := cut_smooth Uo kc' kU' (by omega) sχ z s.fade
        tail := cut_smooth Uo kc' kU' (by omega) sχ z s.tail
        energy := cut_smooth Uo kc' kU' (by omega) sχ z s.energy
        even := fun q i j => by
          show χ q • L.metric q i j = χ q • L.metric q j i
          by_cases hq : q ∈ k'
          · rw [s.even q (kU' hq) i j]
          · rw [z q hq, zero_smul, zero_smul] }
  · show ⟪χ q • L.energy q x, y⟫_ℂ = ⟪x, χ q • L.energy q y⟫_ℂ
    by_cases hq : q ∈ k'
    · rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self q (kU' hq)]
    · rw [z q hq, zero_smul, zero_smul, inner_zero_left, inner_zero_right]
  · exact glue Uo kc' kU' (sχ.continuous.continuousOn.smul cΨ) fun q hq => by rw [z q hq, zero_smul]
  · exact obeys_same (fun q hq => (sm q hq).1.symm) (fun q hq => (sm q hq).2.1.symm) (fun q hq => (sm q hq).2.2.1.symm) (fun q hq => (sm q hq).2.2.2.1.symm) (fun q hq => (sm q hq).2.2.2.2.1.symm) (fun q hq => (sm q hq).2.2.2.2.2.1.symm)
      (fun q hq => (sm q hq).2.2.2.2.2.2.symm) (fun q hq => by simp only [χ1 q hq, one_smul]) K

/-- The coefficients of the usual equation have enough orders on `U` for a law that is smooth in the sense of `Law.Smooth` with the number `n`. -/
structure Fine (U : Set (ι → ℝ)) (n : ℕ) (G : (ι → ℝ) → ι → ι → ℝ) (b a : (ι → ℝ) → ι → ℝ) (r d V : (ι → ℝ) → ℝ) (h : (ι → ℝ) → W →L[ℂ] W) : Prop where
  metric : ∀ i j, ContDiffOn ℝ (n + 3 : ℕ) (fun q => G q i j) U
  even : ∀ q ∈ U, ∀ i j, G q i j = G q j i
  shift : ∀ i, ContDiffOn ℝ (n + 3 : ℕ) (fun q => b q i) U
  single : ∀ i, ContDiffOn ℝ (n + 2 : ℕ) (fun q => a q i) U
  rest : ContDiffOn ℝ (n + 1 : ℕ) r U
  loss : ContDiffOn ℝ (n + 1 : ℕ) d U
  V : ContDiffOn ℝ (n + 3 : ℕ) V U
  energy : ContDiffOn ℝ (n + 1 : ℕ) h U

omit [Fintype ι] in
/-- Coefficients with the orders of `Fine` satisfy what `strong_weak` asks. -/
theorem Fine.fit [Fintype ι] {U : Set (ι → ℝ)} {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (s : Fine U n G b a r d V h) : Fit U G b a r d V h where
  metric i j := (s.metric i j).of_le (by exact_mod_cast (by omega : 2 ≤ n + 3))
  even := s.even
  shift i := (s.shift i).of_le (by exact_mod_cast (by omega : 1 ≤ n + 3))
  single i := (s.single i).of_le (by exact_mod_cast (by omega : 1 ≤ n + 2))
  rest := s.rest.continuousOn
  loss := s.loss.continuousOn
  V := s.V.continuousOn
  energy := s.energy.continuousOn

/-- The law in the weak form is smooth on `U` if the coefficients of the usual equation have the orders of `Fine`. -/
theorem weak_smooth [DecidableEq ι] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (s : Fine U n G b a r d V h) : SmoothOn U (weak G b a r d V h) n where
  metric := s.metric
  shift := s.shift
  V := s.V
  first j := (contDiffOn_const.mul (ContDiffOn.sum fun i _ => slope_order Uo ((s.metric i j).of_le (by exact_mod_cast (by omega : n + 1 + 1 ≤ n + 3))) i)).sub ((s.single j).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2)))
  fade := (ContDiffOn.sum fun i _ => slope_order Uo ((s.shift i).of_le (by exact_mod_cast (by omega : n + 1 + 1 ≤ n + 3))) i).sub (s.loss.div_const 2)
  tail := ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => slope_order Uo (slope_order Uo (s.metric i j) j) i).sub (ContDiffOn.sum fun i _ => slope_order Uo (s.single i) i)).add s.rest
  energy := s.energy
  even := s.even

/-- **From the usual equation on an open set to a smooth law everywhere.** Let the coefficients of the usual equation be smooth on the open set `U`, and let `k` be a compact part of `U`. Then there is one law `L'` that is smooth everywhere, the same as `weak` on `k`, and with a self-adjoint energy if `h` is self-adjoint on `U`. For every `K` and every state that solves the usual equation on `U`, there is a state that is continuous everywhere, the same on `k`, and obeys `L'` in `k`. -/
theorem strong_whole [DecidableEq ι] [CompleteSpace W] {U k : Set (ι → ℝ)} (Uo : IsOpen U) (kc : IsCompact k) (kU : k ⊆ U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (s : Fine U n G b a r d V h) :
    ∃ L' : Law ι W, L'.Smooth n
      ∧ (∀ q ∈ k, L'.metric q = G q ∧ L'.shift q = b q ∧ L'.V q = V q ∧ L'.first q = (weak G b a r d V h).first q ∧ L'.fade q = (weak G b a r d V h).fade q ∧ L'.tail q = (weak G b a r d V h).tail q ∧ L'.energy q = h q)
      ∧ ((∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) → ∀ q x y, ⟪L'.energy q x, y⟫_ℂ = ⟪x, L'.energy q y⟫_ℂ)
      ∧ ∀ K Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ → ∃ Ψ' : (ι → ℝ) → W, Continuous Ψ' ∧ (∀ q ∈ k, Ψ' q = Ψ q) ∧ Obeys L' K k Ψ' := by
  obtain ⟨L', smooth, same, self, state⟩ := whole Uo kc kU (weak_smooth Uo s)
  refine ⟨L', smooth, same, self, fun K Ψ Ψ₁ Ψ₂ so => ?_⟩
  obtain ⟨Ψ', cΨ', e, o⟩ := state Ψ so.cont
  exact ⟨Ψ', cΨ', e, (o K).mp (strong_weak Uo kc kU s.fit so)⟩

#print axioms glue
#print axioms slope_all
#print axioms parts
#print axioms slope_real
#print axioms slope_cont
#print axioms slope_order
#print axioms slope_mul
#print axioms gather
#print axioms point
#print axioms one
#print axioms two
#print axioms turn_cont
#print axioms weak_turn
#print axioms weak_sorted
#print axioms strong_weak
#print axioms obeys_same
#print axioms power_slope
#print axioms power
#print axioms box_smooth
#print axioms box_nonneg
#print axioms box_pos
#print axioms box_zero
#print axioms cut
#print axioms cut_smooth
#print axioms extend
#print axioms whole
#print axioms Fine.fit
#print axioms weak_smooth
#print axioms strong_whole
end Strongweak
