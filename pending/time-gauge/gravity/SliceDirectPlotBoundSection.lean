import SliceDirectPlotBoundCompact

/-! The lift sends every section in the algebraic core to a locally Lipschitz
Hilbert-valued function along admissible plots. -/
noncomputable section

namespace ADM.Slice.Direct
open Filter Set MeasureTheory
open scoped Topology NNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {b : Bundle} {S : Finset X}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : P → Surface} {p : P}

private def rate (Y : P → Surface) (p : P) : Submodule ℂ (Surface → Shift.H) where
  carrier := {F | ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
    ‖F (Y x) - F (Y y)‖ ≤ C * dist x y}
  zero_mem' := ⟨0,le_rfl,univ,univ_mem,fun _ _ _ _ => by simp⟩
  add_mem' {F G} := by
    rintro ⟨C,hC,V,hV,h⟩ ⟨D,hD,W,hW,k⟩
    refine ⟨C+D,add_nonneg hC hD,V ∩ W,inter_mem hV hW,?_⟩
    intro x hx y hy
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
    exact norm_add_le_of_le (h x hx.1 y hy.1) (k x hx.2 y hy.2)
  smul_mem' c _ := by
    rintro ⟨C,hC,V,hV,h⟩
    refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hC,V,hV,?_⟩
    intro x hx y hy
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x hx y hy) (norm_nonneg _)

private theorem tensor_rate {T : ℝ → Surface → ℂ} (ht : Symbolic b S T) (ψ : Shift.H)
    (hy : Plot S Y p) (hg : Good b.patch S (Y p)) :
    ((bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩).val ∈ rate Y p := by
  let z : ↥(bundleCore b S).D := ⟨ht.tensor ψ,ht.in_core ψ⟩
  let F := ((bundleCore b S).rep z).val
  obtain ⟨C,hC,V,hV,k⟩ := ht.plot_bound hy hg
  refine ⟨C*‖ψ‖,mul_nonneg hC (norm_nonneg _),V,hV,?_⟩
  intro x hx y hy'
  change ‖F (Y x) - F (Y y)‖ ≤ C * ‖ψ‖ * dist x y
  rw [mul_right_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (F (Y x)) (F (Y y)),(bundleCore b S).rep_ae z (Y x),
    (bundleCore b S).rep_ae z (Y y)] with r hr h₁ h₂
  rw [hr,Pi.sub_apply]
  change F (Y x) r = ψ r * T (b.p r) (Y x) at h₁
  change F (Y y) r = ψ r * T (b.p r) (Y y) at h₂
  rw [h₁,h₂]
  rw [← mul_sub,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (k _ (b.inside r) x hx y hy') (norm_nonneg _)

theorem section_plot_bound (Ψ : ↥(full b S)) (hy : Plot S Y p) (hg : Good b.patch S (Y p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      ‖Ψ.val (Y x) - Ψ.val (Y y)‖ ≤ C * dist x y := by
  let D := bundleCore b S
  let M : Submodule ℂ ↥D.D := (rate Y p).comap D.sectionMap
  have hs : D.D ≤ M.map D.D.subtype := by
    change Submodule.span ℂ (atoms b S) ≤ M.map D.D.subtype
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨T,ht,ψ,rfl⟩ := hu
    exact ⟨⟨ht.tensor ψ,ht.in_core ψ⟩,tensor_rate ht ψ hy hg,rfl⟩
  obtain ⟨z,rfl⟩ := D.rep_surjective Ψ
  obtain ⟨w,hw,he⟩ := hs z.property
  have e : w = z := Subtype.ext he
  subst w
  exact hw

#print axioms section_plot_bound

end ADM.Slice.Direct
