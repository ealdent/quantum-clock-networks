import TorusUnitary

/-! # Uniform approximate eigenvectors on a compact interval -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

open TorusUnitary (Path)
attribute [local instance] TorusUnitary.Path.realE
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A norm-continuous Hamiltonian and a continuous real branch give a compact
set of defects in operator norm. A single unit sequence controlling each
defect therefore controls the whole interval. No differentiability is needed. -/
theorem uniform_residual (A : TorusUnitary.Path E) {r t : ℝ} (h : ℝ → ℝ)
    (hc : ContinuousOn h (Icc r t)) (x : ℕ → E) (hx : ∀ n, ‖x n‖ = 1)
    (ht : ∀ v ∈ Icc r t, Tendsto (fun n => ‖A.H v (x n) - (h v : ℂ) • x n‖)
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ Icc r t,
      ‖A.H v (x n) - (h v : ℂ) • x n‖ ≤ ε := by
  intro ε he
  let D : ℝ → E →L[ℂ] E := fun v => A.H v - (h v : ℂ) • ContinuousLinearMap.id ℂ E
  have hD : ContinuousOn D (Icc r t) :=
    A.continuous.continuousOn.sub
      ((Complex.continuous_ofReal.comp_continuousOn hc).smul continuousOn_const)
  let O : Icc r t → Set (E →L[ℂ] E) := fun v => Metric.ball (D v.val) (ε/2)
  have hcov : D '' Icc r t ⊆ ⋃ v : Icc r t, O v := by
    rintro _ ⟨v,hv,rfl⟩
    exact mem_iUnion.mpr ⟨⟨v,hv⟩, Metric.mem_ball_self (half_pos he)⟩
  obtain ⟨F,hF⟩ := (isCompact_Icc.image_of_continuousOn hD).elim_finite_subcover
    O (fun _ => Metric.isOpen_ball) hcov
  have h1 : ∀ᶠ n in atTop, ∀ v ∈ F, ‖D v.val (x n)‖ < ε/2 := by
    rw [eventually_all_finset]
    intro v _
    exact (ht _ v.property).eventually (gt_mem_nhds (half_pos he))
  filter_upwards [h1] with n hn v hv
  obtain ⟨w,hw,hwv⟩ := mem_iUnion₂.mp (hF ⟨v,hv,rfl⟩)
  change ‖D v (x n)‖ ≤ ε
  have h2 : ‖D v - D w.val‖ < ε/2 := by
    rw [← dist_eq_norm]
    exact hwv
  have h3 := (D v - D w.val).le_opNorm (x n)
  rw [hx,mul_one] at h3
  exact (norm_le_norm_sub_add _ (D w.val (x n))).trans
    ((add_le_add (h3.trans h2.le) (hn w hw).le).trans_eq (add_halves ε))

#print axioms uniform_residual

end ADM.Quantum.AntiWick.Infinite.Ray
