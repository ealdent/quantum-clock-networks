import SliceDirectDomain

/-! Pointwise local Lipschitz control implies operator-norm local Lipschitz
control by the Baire category theorem. -/
noncomputable section
namespace ADM.Slice.Direct
open Filter Set Metric
open scoped Topology NNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {P : Type} [MetricSpace P] {p : P}

/-- The neighborhood and constant for each vector may depend on that vector.
No regularity in the plot parameter is assumed separately. -/
theorem uniform_plot_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : P → Pair.Op E)
    (hF : ∀ v : E, ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 p, ∀ x ∈ V, ∀ y ∈ V,
      ‖F x v - F y v‖ ≤ C * dist x y) :
    ∃ K : ℝ≥0, ∃ V ∈ 𝓝 p, LipschitzOnWith K F V := by
  let V (n : ℕ) := ball p (1/((n:ℝ)+1))
  let D (i : ℕ × ℕ) := {v : E | ∀ x ∈ V i.1, ∀ y ∈ V i.1,
    ‖(F x - F y) v‖ ≤ (i.2:ℝ) * dist x y}
  have hclosed (i : ℕ × ℕ) : IsClosed (D i) := by
    simp only [D,setOf_forall]
    exact isClosed_biInter fun x _ => isClosed_biInter fun y _ =>
      isClosed_le (F x - F y).continuous.norm continuous_const
  have hcover : ⋃ i, D i = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨C,_,W,hW,hv⟩ := hF v
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨m,hm⟩ := exists_nat_gt C
    have hsub : V n ⊆ W := (ball_subset_ball hn.le).trans hs
    refine mem_iUnion.mpr ⟨(n,m),?_⟩
    exact fun x hx y hy => (hv x (hsub hx) y (hsub hy)).trans
      (mul_le_mul_of_nonneg_right hm.le dist_nonneg)
  obtain ⟨i,u,hu⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨ε,hε,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hu' : u ∈ D i := interior_subset hu
  refine ⟨⟨2 * (i.2:ℝ) / ε,by positivity⟩,V i.1,ball_mem_nhds _ (by positivity),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (mul_nonneg (by positivity) dist_nonneg)
  intro v hv
  have hb : u + (ε:ℂ) • v ∈ D i := by
    apply hs
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,mul_one]
  have h := norm_sub_le_of_le (hb x hx y hy) (hu' x hx y hy)
  rw [map_add,add_sub_cancel_left,map_smul,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hε] at h
  change ‖(F x - F y) v‖ ≤ 2 * (i.2:ℝ) / ε * dist x y
  rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_comm _ ε]
  convert h using 1
  ring

#print axioms uniform_plot_bound
end ADM.Slice.Direct
