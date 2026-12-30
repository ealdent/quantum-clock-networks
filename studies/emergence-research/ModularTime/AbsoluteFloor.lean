import ModularTime.RivalDirection

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {d h : ℝ}

variable {Λ : Type*} [MeasurableSpace Λ] {Y : Λ → ℝ}

theorem energy_origin (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (m t : ℝ) :
    triangle (spec μ (fun x => X x - m)) t = triangle (spec μ X) t := by
  unfold triangle
  rw [shift_spec,shift_spec,map_mul,mul_pow,mul_mul_mul_comm,
    sq,← Complex.exp_add,← Complex.exp_conj,← Complex.exp_add]
  have e : ((↑(-(t*m)):ℂ)*Complex.I+↑(-(t*m))*Complex.I) +
      conj ((↑(-(2*t*m)):ℂ)*Complex.I) = 0 := by
    rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  rw [e,Complex.exp_zero,one_mul]

/-- Explicitly allow different lower bounds and any positive scale
factor, and require all three times to lie in the specified window. -/
theorem orientation (hx : Measurable X) (hy : Measurable Y) {a b : ℝ}
    (low : ∀ x, a ≤ X x) (lo : ∀ y, b ≤ Y y) (high : unbounded μ X)
    (ν : Measure Λ) [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ t, 0 < t ∧ 2*t < d ∧
      (triangle (spec μ X) t * triangle (spec ν Y) (c*t)).im ≠ 0 := by
  have e : unbounded μ (fun x => X x-a) := by
    intro s
    simpa only [le_sub_iff_add_le] using high (s+a)
  obtain ⟨t,v,k⟩ := no_rival (hx.sub (measurable_const (a := a)))
    (hy.sub (measurable_const (a := b))) (fun x => sub_nonneg.mpr (low x))
    (fun y => sub_nonneg.mpr (lo y)) e ν hc (show 0 < d/3 by positivity)
  rw [energy_origin,energy_origin] at k
  exact ⟨t,v.1,by linarith [v.2],k⟩

end
end ModularTime.Orientation
