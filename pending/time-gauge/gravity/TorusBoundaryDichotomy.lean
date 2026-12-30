import TorusBoundaryBalance

/-! # Binary discrimination using one pair of vectors in a dense subspace -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open Filter Set
open AntiWick.Infinite.Ray (Approx)
open TorusTomography (Probe unit unit_norm)
open scoped InnerProductSpace ComplexConjugate
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open TorusRead (read probability read_mem)
open TorusTomography (dense_probe value_cont transport)
variable [CompleteSpace E]
attribute [local instance] TorusUnitary.Path.realE
variable {D : Submodule ℂ E}
variable (A : TorusUnitary.Path E) (κ s r t : ℝ)

theorem nearly_orthogonal (h : ∀ z : ℂ, ‖z‖ = 1 → Approx (A.U κ r t) z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p x : E, ‖p‖ = 1 ∧ ‖x‖ = 1 ∧
      1 - ε < read A κ s p x r - read A κ s p x t := by
  obtain ⟨v,hv,h0⟩ := low_survival h (Real.sqrt_pos.2 he)
  refine ⟨v,A.U κ r s v,hv,(A.U_norm _ _ _ _).trans hv,?_⟩
  rw [TorusTomography.transport A κ s r v v,TorusRead.read_initial]
  have hvv : probability v v = 1 := by
    rw [probability,inner_self_eq_norm_sq_to_K,hv]; simp
  rw [hvv]
  apply sub_lt_sub_left
  exact (sq_lt_sq' (by linarith [norm_nonneg ⟪v,A.U κ r t v⟫_ℂ]) h0).trans_eq (Real.sq_sqrt he.le)

theorem dichotomy (hD : Dense (D : Set E))
    (h : ∀ z : ℂ, ‖z‖ = 1 → Approx (A.U κ r t) z) {ε : ℝ} (he : 0 < ε) :
    ∃ w : Probe D, 1 - ε < read A κ s w.p w.x r ∧ read A κ s w.p w.x t < ε := by
  obtain ⟨p,x,hp,hx,hm⟩ := nearly_orthogonal A κ s r t h he
  let f : E × E → ℝ := fun w => max (read A κ s w.1 w.2 r - read A κ s w.1 w.2 t - (1-ε)) 0
  have hc : Continuous f := (((value_cont A κ s r).sub
    (value_cont A κ s t)).sub continuous_const).max continuous_const
  have hn : f (p,x) ≠ 0 :=
    (lt_of_lt_of_le (sub_pos.mpr hm) (le_max_left _ 0)).ne'
  obtain ⟨w,hw⟩ := dense_probe hD hp hx f hc hn
  have hg : 1 - ε < read A κ s w.p w.x r - read A κ s w.p w.x t := by
    by_contra! hh
    exact hw (max_eq_right (sub_nonpos.mpr hh))
  have h₁ := (read_mem A κ s r _ _ w.p_unit w.x_unit).2
  have h₂ := (read_mem A κ s t _ _ w.p_unit w.x_unit).1
  exact ⟨w,by linarith,by linarith⟩

#print axioms nearly_orthogonal
#print axioms dichotomy

end ADM.Quantum.TorusAtlas.Clip.Boundary
