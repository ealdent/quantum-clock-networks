import ForcedOnly

/-! # From two weak normal residuals to escape in probability

The second residual must tend to zero after multiplication by the
second moment of the first test. Both the algebra and energy may vary. -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1000000

variable {ι : Type*} {l : Filter ι} {W : ι → Submodule ℂ Wave}
  {ℓ : ι → Wave →ₗ[ℂ] ℂ} {u : ι → Interaction} {Λ : ι → ℝ} {c : ι → ℂ}

def firstError (q : Wave →ₗ[ℂ] ℂ) (v : Interaction) (D : ℝ) (b : ℂ) :=
  (q (defect v D 1 b escapeTest)).re

def secondError (q : Wave →ₗ[ℂ] ℂ) (v : Interaction) (D : ℝ) (b : ℂ) :=
  (q (potentialError v D 1 b)).re * (q (waveMul escapeTest escapeTest)).re

theorem moment_limit (h : ∀ i, Axes (W i) (u i) (Λ i)) (o : ∀ i, Ordered (W i) (ℓ i))
    (a : Tendsto (fun i => firstError (ℓ i) (u i) (Λ i) (c i)) l (𝓝 0))
    (b : Tendsto (fun i => secondError (ℓ i) (u i) (Λ i) (c i)) l (𝓝 0)) :
    Tendsto (fun i => (ℓ i inverseMoment).re) l (𝓝 0) := by
  let d := fun i => firstError (ℓ i) (u i) (Λ i) (c i) - (ℓ i inverseMoment).re
  have e : Tendsto (fun i => (d i)^2) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      (fun _ => sq_nonneg _) (fun i => (h i).residual (o i) (c i))
  have t : Tendsto d l (𝓝 0) := by
    have s := e.sqrt
    simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at s
    have u := s.neg
    rw [neg_zero] at u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le u s
      (fun i => neg_abs_le (d i)) (fun i => le_abs_self (d i))
  simpa only [d,sub_sub_cancel,sub_zero] using a.sub t

theorem escape_from_residuals {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {σ : ∀ i, Ω i → Q} [∀ i, IsProbabilityMeasure (μ i)]
    (h : ∀ i, Axes (W i) (u i) (Λ i)) (m : ∀ i, Law (W i) (ℓ i) (μ i) (σ i))
    (a : Tendsto (fun i => firstError (ℓ i) (u i) (Λ i) (c i)) l (𝓝 0))
    (b : Tendsto (fun i => secondError (ℓ i) (u i) (Λ i) (c i)) l (𝓝 0))
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun i => (μ i).real {x | region.calculus.value (σ i x) metric.v ≤ r}) l (𝓝 0) :=
  Law.escape m (fun i => (h i).moment_mem)
    (moment_limit h (fun i => (m i).ordered) a b) r hr

#print axioms moment_limit
#print axioms escape_from_residuals
end ADM.Quantum.Forced
