import Einstein
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/- Universes that are the same everywhere in space, without positive curvature. Here every assumption about general relativity is proved, so nothing about the classical side is left open.
   The curvature `c` is any function of the state of the waves. All direct action between the waves of the longest kind is in it. -/
namespace Alike
open Set Filter Topology Sinks Beside Upheld Paired Positive York Einstein MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

variable {Z : Type*} [TopologicalSpace Z] {a Λ : ℝ}

/-- The square of the expansion rate: the curvature falls like the power -2/3 of the volume, the motion of the waves and of fields like the power -2. -/
noncomputable def pull (c s : Z →ᵇ ℝ) (v : ℝ) : Z →ᵇ ℝ := (v ^ (-(2 / 3) : ℝ)) • c + (v ^ (-2 : ℝ)) • s

noncomputable def pull' (c s : Z →ᵇ ℝ) (v : ℝ) : Z →ᵇ ℝ := (-(2 / 3) / v * v ^ (-(2 / 3) : ℝ)) • c + (-2 / v * v ^ (-2 : ℝ)) • s

/-- A universe that is the same everywhere is one of the family, with a single point for the whole of space. -/
theorem family (a0 : 0 < a) (Λ0 : 0 < Λ) {c s : Z →ᵇ ℝ} (hc : ∀ z, 0 ≤ c z) (hs : ∀ z, 0 ≤ s z) :
    Family (M := Unit) a Λ 0 (fun _ => Measure.dirac ()) (fun z φ x => -c z * φ x) (fun v _ _ => v ^ (1 / 6 : ℝ)) (fun v _ _ => 1 / 6 / v * v ^ (1 / 6 : ℝ))
      (fun v z _ => s z * ((v ^ (1 / 6 : ℝ)) ^ 7)⁻¹) (fun v z _ => -7 * s z * ((v ^ (1 / 6 : ℝ)) ^ 8)⁻¹) (pull c s) (pull' c s) := by
  have root : ∀ v, a ≤ v → 0 < v ^ (1 / 6 : ℝ) ∧ (v ^ (1 / 6 : ℝ)) ^ 6 = v ∧ v ^ (-(2 / 3) : ℝ) = ((v ^ (1 / 6 : ℝ)) ^ 4)⁻¹ ∧ v ^ (-2 : ℝ) = ((v ^ (1 / 6 : ℝ)) ^ 12)⁻¹ := fun v hv => by
    have v0 := a0.trans_le hv
    refine ⟨Real.rpow_pos_of_pos v0 _, ?_, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul v0.le]; norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul v0.le, ← Real.rpow_neg v0.le]; norm_num
    · rw [← Real.rpow_natCast, ← Real.rpow_mul v0.le, ← Real.rpow_neg v0.le]; norm_num
  refine torus a0 Λ0 (fun v hv z => ?_) (fun v hv z _ => ?_) (fun z φ p n x => ?_) (fun v hv => ?_)
  · obtain ⟨w0, w6, w4, w12⟩ := root v hv
    have v0 := a0.trans_le hv
    have val : pull c s v z = ((v ^ (1 / 6 : ℝ)) ^ 4)⁻¹ * c z + ((v ^ (1 / 6 : ℝ)) ^ 12)⁻¹ * s z := by simp [pull, w4, w12]
    have val' : pull' c s v z = -(2 / 3) / v * ((v ^ (1 / 6 : ℝ)) ^ 4)⁻¹ * c z + -2 / v * ((v ^ (1 / 6 : ℝ)) ^ 12)⁻¹ * s z := by simp [pull', w4, w12]
    rw [val, val']
    set w := v ^ (1 / 6 : ℝ)
    refine ⟨v0, fun _ => w0, fun _ => ?_, fun _ => ?_, by simp [w6], ?_, fun _ => ?_, ?_, .of_finite, .of_finite, .of_finite, .of_finite, .of_finite⟩
    · field_simp; ring
    · rw [← w6]; field_simp; ring
    · rw [integral_dirac, ← w6]; field_simp
    · have := hs z
      have e : -7 * s z * (w ^ 8)⁻¹ * w = -7 * (s z * (w ^ 7)⁻¹) := by field_simp
      rw [e]
      have : 0 ≤ s z * (w ^ 7)⁻¹ := by positivity
      linarith
    · rw [integral_dirac, integral_dirac]; apply le_of_eq; field_simp
  · obtain ⟨w0, -⟩ := root v hv
    have := hs z
    positivity
  · have := n x
    have := mul_nonneg (hc z) (p x).le
    simp only at *
    linarith
  · have v0 := a0.trans_le hv
    exact ((power v0).smul_const c).add ((power v0).smul_const s)

/-- **One time out of general relativity, without an open assumption on the classical side.** Take any universes that are the same everywhere in space, without positive curvature, with any direct action between the waves in it.
    Every rule that turns energies into operators and keeps them from being negative gives an equation without time whose solutions are exactly the pairs of histories in one time. -/
theorem one_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Q : (Z →ᵇ ℝ) →L[ℝ] (E →L[ℂ] E)} (hQ : Rule Q) (unit : ∀ x, (⟪x, Q 1 x⟫_ℂ).re ≤ ‖x‖ ^ 2) (a0 : 0 < a) (Λ0 : 0 < Λ)
    {c s : Z →ᵇ ℝ} (hc : ∀ z, 0 ≤ c z) (hs : ∀ z, 0 ≤ s z) (κ : ℝ) {g f : ℝ → E} (T : Timeless (energy Q Λ (pull c s)) κ a g f) :
    ∃ ψ χ, (Lives (energy Q Λ (pull c s)) κ a ψ ∧ Lives (energy Q Λ (pull c s)) (-κ) a χ) ∧ Tendsto (fun v => g v - ψ v) atTop (𝓝 0) ∧ Tendsto (fun v => f v - χ v) atTop (𝓝 0) := by
  have h := holds hQ unit (family a0 Λ0 hc hs)
  obtain ⟨ψ, χ, l, near, -⟩ := to_one_time h T
  have t := (far_fades (κ := κ) h).mul_const (max ‖g a‖ ‖f a‖)
  rw [zero_mul] at t
  exact ⟨ψ, χ, l, squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop a] with v hv using (near v hv).1) t, squeeze_zero_norm' (by filter_upwards [eventually_ge_atTop a] with v hv using (near v hv).2) t⟩

end Alike

#print axioms Alike.family
#print axioms Alike.one_time
