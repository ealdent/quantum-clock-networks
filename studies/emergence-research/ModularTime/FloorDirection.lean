import ModularTime.MomentCeiling
import ModularTime.LinearAtFloor

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {d h : ℝ}

def unbounded (μ : Measure Ω) (X : Ω → ℝ) :=
  ∀ b : ℝ, 0 < μ.real {x | b ≤ X x}

theorem centered (hx : Measurable X) (low : 0 ≤ᶠ[ae μ] X) (hd : 0 < d)
    (real : ∀ t ∈ Ioc 0 d, (triangle (spec μ X) t).im = 0) :
    ∃ b > 0, ∀ t, |t| ≤ b → (∫ x, sin (t*(X x-(∫ u, X u ∂μ))) ∂μ) = 0 := by
  obtain ⟨-,b,u,h⟩ := phase_line hx low hd real
  let m := ∫ x, X x ∂μ
  have pos (t : ℝ) (ht : t ∈ Ioc 0 b) :
      (∫ x, sin (t*(X x-m)) ∂μ) = 0 := by
    rw [← imaginary μ (hx.sub (measurable_const (a := m))) t, shift_spec]
    have s := Complex.norm_mul_exp_arg_mul_I (spec μ X t)
    rw [h t ht] at s
    change (↑‖spec μ X t‖ : ℂ) * Complex.exp (↑(m*t)*Complex.I) = _ at s
    conv_lhs =>
      rw [← s,mul_left_comm,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
        mul_comm m t,neg_add_cancel]
    simp
  refine ⟨b,u,fun t ht => ?_⟩
  rcases lt_trichotomy t 0 with a|rfl|a
  · have z := pos (-t) ⟨by linarith,by rwa [abs_of_neg a] at ht⟩
    simpa only [neg_mul,sin_neg,integral_neg,neg_eq_zero,m] using z
  · simp
  exact pos t ⟨a,by rwa [abs_of_pos a] at ht⟩

theorem ceiling (hx : Measurable X) (low : 0 ≤ᶠ[ae μ] X) (hd : 0 < d)
    (real : ∀ t ∈ Ioc 0 d, (triangle (spec μ X) t).im = 0)
    {B : ℝ} (hb : 2*(∫ x, X x ∂μ) < B) :
    μ.real {x | B ≤ X x} = 0 := by
  let m := ∫ x, X x ∂μ
  obtain ⟨b,u,h⟩ := centered hx low hd real
  have p : 0 ≤ m := integral_nonneg_of_ae low
  have q : ∀ᵐ x ∂μ, -m ≤ X x - m := by
    filter_upwards [low] with x hx'
    change 0 ≤ X x at hx'
    linarith
  have w : m < B-m := by unfold m; linarith
  simpa only [sub_le_sub_iff_right] using
    no_tail (hx.sub (measurable_const (a := m))) u p q h w

/-- A floor, no ceiling on the observed energy, and any short
window imply a nonreal loop on three equally spaced readings. -/
theorem direction (hx : Measurable X) (low : 0 ≤ᶠ[ae μ] X)
    (high : unbounded μ X) (hd : 0 < d) :
    ∃ t ∈ Ioc 0 d, (triangle (spec μ X) t).im ≠ 0 := by
  by_contra! a
  have h := ceiling hx low hd a (lt_add_one _)
  exact (high _).ne' h

end
end ModularTime.Orientation
