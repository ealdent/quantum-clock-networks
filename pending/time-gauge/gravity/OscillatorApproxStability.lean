import OscillatorApproxTransport

/-! # Endpoint stability from the integrated local constraint residual -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


theorem moving_at {F : R → P} (h : Section F) (m : ℝ) {c : ℝ} (hc : c ≠ 0)
    (σ τ r : R) (s : ℝ) (hs : Profile.Positive (σ + s • r)) :
    HasDerivAt (fun t : ℝ => state m c (σ + t • r) τ (embed (F (σ + t • r))))
      ((Complex.I / (c:ℂ)) • state m c (σ + s • r) τ (residual m c F (σ + s • r) r)) s := by
  have a := moving_derivative h m hc hs τ r
  rw [hasDerivAt_iff_tendsto_slope_zero] at a ⊢
  simpa only [zero_add,add_smul,add_assoc,zero_smul,add_zero] using a

/-- A quantitative propagation estimate along every positive segment.
There is no factor depending on the state or on the size of the lapse. -/
theorem stability {F : R → P} (h : Section F) (m : ℝ) {c : ℝ} (hc : c ≠ 0)
    {σ τ : R} (hσ : Profile.Positive σ) (hτ : Profile.Positive τ)
    {δ : ℝ} (b : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖residual m c F (σ + t • (τ - σ)) (τ - σ)‖ ≤ δ) :
    ‖embed (F τ) - state m c σ τ (embed (F σ))‖ ≤ ‖Complex.I / (c:ℂ)‖ * δ := by
  let α (t : ℝ) := σ + t • (τ - σ)
  have a := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => state m c (α t) τ (embed (F (α t))))
    (f' := fun t => (Complex.I / (c:ℂ)) • state m c (α t) τ (residual m c F (α t) (τ-σ)))
    (C := ‖Complex.I / (c:ℂ)‖ * δ)
    (fun s hs => (moving_at h m hc σ τ (τ-σ) s (positive_segment hσ hτ hs)).hasDerivWithinAt)
    (fun s hs => by
      rw [norm_smul,state_norm]
      exact mul_le_mul_of_nonneg_left (b s hs) (norm_nonneg _))
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [α,one_smul,add_sub_cancel,zero_smul,add_zero,state_self,sub_zero,norm_one,mul_one]
    using a

/-- A minimal test for membership in the closure. On each segment one
admissible approximant must fit the two endpoints and have a uniformly
small residual in the segment's direction. -/
def SegmentClosure (m c : ℝ) (Ψ : R → Space) : Prop :=
  ∀ σ τ, Profile.Positive σ → Profile.Positive τ → ∀ δ : ℝ, 0 < δ →
    ∃ F, Section F ∧ ‖embed (F σ) - Ψ σ‖ < δ ∧ ‖embed (F τ) - Ψ τ‖ < δ ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ‖residual m c F (σ + t • (τ - σ)) (τ - σ)‖ < δ

variable {m c : ℝ} {Ψ : R → Space}

theorem SegmentClosure.propagate (u : SegmentClosure m c Ψ) (hc : c ≠ 0)
    {σ τ : R} (hσ : Profile.Positive σ) (hτ : Profile.Positive τ) :
    Ψ τ = state m c σ τ (Ψ σ) := by
  by_contra he
  let V := state m c σ τ
  let d := dist (Ψ τ) (V (Ψ σ))
  have hd : 0 < d := dist_pos.mpr he
  let a := ‖Complex.I / (c:ℂ)‖
  have ha : 0 ≤ a := norm_nonneg _
  let δ := d / (a+2)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨F,hf,e,g,b⟩ := u σ τ hσ hτ δ dp
  have w := stability hf m hc hσ hτ (fun t ht => (b t ht).le)
  have h1 : dist (Ψ τ) (embed (F τ)) < δ := by rw [dist_comm,dist_eq_norm]; exact g
  have h2 : dist (embed (F τ)) (V (embed (F σ))) ≤ a*δ := by rw [dist_eq_norm]; exact w
  have h3 : dist (V (embed (F σ))) (V (Ψ σ)) < δ := by rw [V.isometry.dist_eq,dist_eq_norm]; exact e
  have h4 : d < δ + a*δ + δ :=
    (dist_triangle4 _ (embed (F τ)) (V (embed (F σ))) _).trans_lt
      (add_lt_add (add_lt_add_of_lt_of_le h1 h2) h3)
  have h5 : δ + a*δ + δ = d := by
    rw [show δ + a*δ + δ = δ * (a+2) by ring]
    exact div_mul_cancel₀ _ (by positivity)
  exact (lt_irrefl d) (h4.trans_eq h5)

theorem SegmentClosure.solution (u : SegmentClosure m c Ψ) (hc : c ≠ 0) :
    Solution m c Ψ := by
  have e (σ : R) (hσ : Profile.Positive σ) (r : R) :
      ∀ᶠ t : ℝ in 𝓝 0, Ψ (σ + t • r) = state m c σ (σ + t • r) (Ψ σ) :=
    ((Variation.line σ r).positive (by simpa using hσ)).mono fun _ ht => u.propagate hc hσ ht
  refine ⟨hc,fun σ hσ r => ⟨‖Ψ σ‖,?_⟩,?_⟩
  · filter_upwards [e σ hσ r] with t ht
    rw [ht,state_norm]
  intro σ hσ r p
  have a := state_weak m c σ hσ r (Ψ σ) p
  rw [state_self] at a
  apply a.congr_of_eventuallyEq
  filter_upwards [e σ hσ r] with t ht
  rw [ht]

#print axioms stability
#print axioms SegmentClosure.propagate
#print axioms SegmentClosure.solution
end ADM.Quantum.HalfFock.Oscillator.Approx
