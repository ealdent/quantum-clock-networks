import ModularTime.PhaseMean

namespace ModularTime.Orientation
open Real Set MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → ℝ} {d h : ℝ}

variable {m : ℝ}

theorem moment_bound (hx : Measurable X) (hd : 0 < d)
    (hm : 0 ≤ m) (floor : ∀ᵐ x ∂μ, -m ≤ X x)
    (zero : ∀ u, |u| ≤ d → (∫ x, sin (u*X x) ∂μ) = 0) (k : ℕ) :
    Integrable (fun x => (X x)^(2*k+1)+m^(2*k+1)) μ ∧
    (∫ x, (X x)^(2*k+1)+m^(2*k+1) ∂μ) ≤ m^(2*k+1) := by
  apply positive_fatou (g := fun h x => wave k h (X x) + m^(2*k+1)) (by positivity)
  · exact ((hx.pow_const _).add measurable_const).aestronglyMeasurable
  · filter_upwards [floor] with x hxx
    have odd : Odd (2*k+1) := ⟨k,rfl⟩
    have a := odd.strictMono_pow.monotone hxx
    rw [odd.neg_pow] at a
    exact neg_le_iff_add_nonneg.mp a
  · intro x
    exact (wave_limit k (X x)).add_const _
  have b : 0 < d/(k+1:ℝ) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds b)] with h p e
  have q : 0 < h := p
  have v := (wave_avg μ hx k q).1
  refine ⟨v.add (integrable_const _),?_,?_⟩
  · filter_upwards [floor] with x hxx
    exact neg_le_iff_add_nonneg.mp (wave_above hm hxx k h)
  · have h1 : (k+1:ℝ)*h ≤ d := by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp e
    rw [integral_add v (integrable_const _),wave_zero hx zero q k h1]
    simp

theorem tail_bound (hx : Measurable X) (hd : 0 < d) (hm : 0 ≤ m)
    (floor : ∀ᵐ x ∂μ, -m ≤ X x)
    (zero : ∀ u, |u| ≤ d → (∫ x, sin (u*X x) ∂μ) = 0)
    {B : ℝ} (b : m < B) (k : ℕ) :
    μ.real {x | B ≤ X x} ≤ (m/B)^(2*k+1) := by
  have p := hm.trans_lt b
  obtain ⟨i,v⟩ := moment_bound hx hd hm floor zero k
  have s : MeasurableSet {x | B ≤ X x} := measurableSet_le measurable_const hx
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_trans _ v
  rw [← smul_eq_mul,← integral_indicator_const _ s]
  apply integral_mono_ae ((integrable_const _).indicator s) i
  filter_upwards [floor] with x hxx
  simp only [Set.indicator_apply, mem_setOf_eq]
  have odd : Odd (2*k+1) := ⟨k,rfl⟩
  split
  next h => exact le_add_of_le_of_nonneg (odd.strictMono_pow.monotone h) (by positivity)
  next =>
    have u := odd.strictMono_pow.monotone hxx
    rw [odd.neg_pow] at u
    linarith

theorem no_tail (hx : Measurable X) (hd : 0 < d) (hm : 0 ≤ m)
    (floor : ∀ᵐ x ∂μ, -m ≤ X x)
    (zero : ∀ u, |u| ≤ d → (∫ x, sin (u*X x) ∂μ) = 0)
    {B : ℝ} (b : m < B) : μ.real {x | B ≤ X x} = 0 := by
  have p := hm.trans_lt b
  have a : 0 ≤ m/B := div_nonneg hm p.le
  have h : m/B < 1 := (div_lt_one p).mpr b
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one a h
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto q
  refine Eventually.of_forall fun k => le_trans (tail_bound hx hd hm floor zero b k) ?_
  exact pow_le_pow_of_le_one a h.le (by omega)

end
end ModularTime.Orientation
