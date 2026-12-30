import ModularTime.FloorDirection

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {d h : ℝ}

variable {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} [IsProbabilityMeasure ν]
variable {Y : Λ → ℝ}

theorem sum_law (μ : Measure Ω) (ν : Measure Λ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (X : Ω → ℝ) (Y : Λ → ℝ) (c t : ℝ) :
    spec (μ.prod ν) (fun z => X z.1 + c*Y z.2) t = spec μ X t * spec ν Y (c*t) := by
  unfold spec
  rw [← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Even a different law with an energy floor at an arbitrary rate
cannot reproduce all opposite triangle phases. A complex number
and a positively scaled conjugate would have real product. -/
theorem no_rival (hx : Measurable X) (hy : Measurable Y)
    (low : ∀ x, 0 ≤ X x) (lo : ∀ y, 0 ≤ Y y) (high : unbounded μ X)
    (ν : Measure Λ) [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ t ∈ Ioc 0 d, (triangle (spec μ X) t * triangle (spec ν Y) (c*t)).im ≠ 0 := by
  let Z : Ω × Λ → ℝ := fun z => X z.1 + c*Y z.2
  have hZ : Measurable Z := by unfold Z; fun_prop
  have h₀ : 0 ≤ᶠ[ae (μ.prod ν)] Z :=
    Eventually.of_forall fun z => add_nonneg (low _) (mul_nonneg hc.le (lo _))
  have h₁ : unbounded (μ.prod ν) Z := by
    intro s
    have a : {x | s ≤ X x} ×ˢ (Set.univ : Set Λ) ⊆ {z | s ≤ Z z} := by
      intro z h
      exact le_add_of_le_of_nonneg h.1 (mul_nonneg hc.le (lo z.2))
    apply lt_of_lt_of_le _ (measureReal_mono a)
    simpa [measureReal_prod_prod] using high s
  obtain ⟨t,u,p⟩ := direction hZ h₀ h₁ hd
  refine ⟨t,u,?_⟩
  unfold triangle at p ⊢
  unfold Z at p
  rw [sum_law,sum_law,map_mul,mul_pow,show c*(2*t) = 2*(c*t) by ring,
    mul_mul_mul_comm] at p
  exact p

end
end ModularTime.Orientation
