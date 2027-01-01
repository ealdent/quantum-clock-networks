import GraphCurvatureWitness

/-! # A uniform cost of resolving the inner curvature output

The extra assumption is a graph-norm bound on single fixed-weight
quadratic Fourier tests, supplied by the chart score estimate.
-/
noncomputable section
namespace ADM.GraphKinematics.Curvature
open Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {Ω X C : Type} [MeasurableSpace Ω] {μ : Measure Ω} [TopologicalSpace X]
    {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {q : Tensor D} {W : s.Potential} {H : s.Operator} {x : Lp ℂ 2 μ}
    {κ : ℂ} {N M : X → ℂ}

namespace Survey
variable (w : Survey s d C κ N M)

def Control (H : s.Operator) : Prop := ∀ k l m p, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
  ‖H (s.insertion (p*((w.rays k l).carrier m).test n))‖ ≤ K * (n:ℝ)^38

/-- Quantitative version of unbounded adjoint pairing. At every sufficiently
late scale the three bounds hold for the very same common test. -/
theorem bounds [IsProbabilityMeasure μ] (ho : ∃ t, N t * M t ≠ 0)
    (v : s.Variation q W x d) (h : s.Develops q W H) (hc : w.Control H) :
    ∃ B K ε : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 0 < ε ∧ ∀ᶠ r : ℕ in atTop, ∃ a : D,
      ‖s.J a‖ ≤ Mode.dropTwo r * B ∧ ‖H (s.insertion a)‖ ≤ K * (r:ℝ)^38 ∧
      ε < ‖⟪x,H (s.insertion a)⟫_ℂ‖ := by
  obtain ⟨k,l,m,p,B,ε,hB,hε,hw⟩ := w.witness ho v h
  obtain ⟨K,hK,hb⟩ := hc k l m p
  refine ⟨B,K*2^38,ε,hB,by positivity,hε,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with r hr hp
  obtain ⟨n,hn,ht,h₁,h₂⟩ := hr
  refine ⟨_,h₁.trans (mul_le_mul_of_nonneg_right ?_ hB),
    (hb n (hp.trans_le hn)).trans ?_,h₂⟩
  · have hle : (r:ℝ) ≤ n := by exact_mod_cast hn
    have hi : (n:ℝ)⁻¹ ≤ (r:ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hle
    exact pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ hK
  apply pow_le_pow_left₀ (by positivity)
  rw [two_mul]
  exact_mod_cast ht.le

/-- z may belong to any symmetric extension, with output g. The same
estimate even holds throughout the full adjoint graph. -/
theorem cost [IsProbabilityMeasure μ] (ho : ∃ t, N t * M t ≠ 0)
    (v : s.Variation q W x d) (h : s.Develops q W H) (hc : w.Control H) :
    ∃ B K ε : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 0 < ε ∧ ∀ᶠ r : ℕ in atTop,
      ∀ z g : Lp ℂ 2 μ, (∀ a : D, ⟪z,H (s.insertion a)⟫_ℂ = ⟪g,s.J a⟫_ℂ) →
        ε < ‖x-z‖ * (K * (r:ℝ)^38) + ‖g‖ * (Mode.dropTwo r * B) := by
  obtain ⟨B,K,ε,hB,hK,hε,hw⟩ := w.bounds ho v h hc
  refine ⟨B,K,ε,hB,hK,hε,?_⟩
  filter_upwards [hw] with r hr
  obtain ⟨a,ha,h₁,h₂⟩ := hr
  intro z g hg
  have he : ⟪x,H (s.insertion a)⟫_ℂ =
      ⟪x-z,H (s.insertion a)⟫_ℂ + ⟪g,s.J a⟫_ℂ := by
    rw [inner_sub_left,hg,sub_add_cancel]
  rw [he] at h₂
  exact h₂.trans_le ((norm_add_le _ _).trans
    (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))))

end Survey
#print axioms Survey.bounds
#print axioms Survey.cost
end ADM.GraphKinematics.Curvature
