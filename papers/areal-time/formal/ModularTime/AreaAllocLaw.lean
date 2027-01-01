import ModularTime.AreaAllocStrict

/-! The decrease theorem assembled from a finite optimizing mixture at
each interior speed. Existence of such dual support data, the success curve
bound and its concavity are analytic inputs from the paper. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter

structure Witness (f : ℝ → ℝ) (T B : ℝ) where
  n : ℕ
  w : Fin n → ℝ
  X : Fin n → ℝ
  d : Fin n → ℝ
  a : ℝ
  μ : Fin n → Measure (ℝ × ℝ)
  prob : ∀ i, IsProbabilityMeasure (μ i)
  pos : 0 < a
  weight : ∀ i, 0 < w i
  mass : ∑ i, w i=1
  overlap : cos B ≤ ∑ i, w i*cos (X i)
  angle : ∀ i, X i ∈ Icc (0:ℝ) (π/2)
  charge : ∀ i, 0 ≤ d i
  paid : 0 < ∑ i, w i*d i
  mean : ∀ i, (∫ p, cos p.1 ∂μ i)=cos (X i)
  cost : ∀ i, (∫ p, p.2^2 ∂μ i)=(d i)^2
  principal : ∀ i, ∀ᵐ p ∂μ i, |p.2| ≤ π
  optimal : ∀ i, 0 < d i → BestInput (μ i) Prod.fst Prod.snd a (d i)
  spread : ∀ i, 0 < d i → ∀ v : ℝ, ¬∀ᵐ p ∂μ i, cos (p.1+p.2)=v
  free : ∀ i, d i=0 → cos (X i) < cos B ∨
      ∃ G : ℝ → ℝ, ConcaveOn ℝ (Ici 0) G ∧ (∀ z, π ≤ z → G z ≤ G π) ∧
      (∀ z ∈ Icc (0:ℝ) π, a*cos z+G z ≤ a*cos (X i)+G (X i)) ∧
      ∀ j, 0 < d j → a*cos (X i)+G (X i) ≤ a*cos (X j)+G (X j+d j)-d j
  support : ∀ y ∈ Icc (0:ℝ) T, f B-B+a*(cos y-cos B) ≤ f y-y

theorem Witness.slope {T B : ℝ} {f : ℝ → ℝ} (W : Witness f T B)
    (hb : B ∈ Icc (0:ℝ) (π/2)) : 1 < W.a*sin B := by
  refine mixed_sine W.pos hb W.weight W.mass W.overlap W.angle W.charge W.paid ?_ W.free
  intro i h
  letI := W.prob i
  have hi : Integrable (fun p : ℝ × ℝ => p.2^2) (W.μ i) := by
    apply Integrable.of_bound (by fun_prop) (π^2)
    filter_upwards [W.principal i] with p hp
    rw [norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hs := (W.optimal i h).stationary measurable_fst measurable_snd
    (W.principal i) W.pos h (W.cost i)
  exact gap_strict measurable_fst hi (W.cost i) (W.mean i) W.pos h hs (W.spread i h)

theorem allocation_law {T : ℝ} {f : ℝ → ℝ} (hT : T ≤ π/2)
    (hc : ContinuousOn f (Icc 0 T))
    (hw : ∀ B ∈ Ioo (0:ℝ) T, Nonempty (Witness f T B)) :
    StrictAntiOn f (Icc 0 T) := by
  refine total_strict ?_ hc
  intro B hB
  obtain ⟨W⟩ := hw B hB
  exact ⟨W.a,W.pos,W.slope ⟨hB.1.le,hB.2.le.trans hT⟩,W.support⟩

end ModularTime.Gowdy.HistoryReader.Allocation
