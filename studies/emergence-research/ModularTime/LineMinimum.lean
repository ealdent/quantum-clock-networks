import ModularTime.LineAverage

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {X I : Type*}

theorem compare {u v : H} (h : ⟪(0:H)-u,v-u⟫_ℝ ≤ 0) :
    ‖u‖^2 + ‖v-u‖^2 ≤ ‖v‖^2 := by
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real,real_inner_comm]
  linarith

/-- A finite-probability average has infimum given by a fixed vector.
Even a topology or ordering of the labels is unnecessary. -/
theorem minimum [CompleteSpace H] [Nonempty X] (h : X → H)
    (T : I → H ≃ₗᵢ[ℝ] H) (action : ∀ i x, T i (h x) ∈ range h) :
    ∃ u ∈ closure (convexHull ℝ (range h)), (∀ i, T i u = u) ∧
       IsGLB (averages (kernel h)) (‖u‖^2) := by
  let S := convexHull ℝ (range h)
  have k : Convex ℝ (closure S) := (convex_convexHull ℝ _).closure
  have n : (closure S).Nonempty := (range_nonempty h).mono
    (Subset.trans (subset_convexHull ℝ _) subset_closure)
  obtain ⟨u,b,e⟩ := exists_norm_eq_iInf_of_complete_convex n isClosed_closure.isComplete k 0
  have r := (norm_eq_iInf_iff_real_inner_le_zero k b).mp e
  refine ⟨u,b,?_,?_⟩
  · intro i
    have m := compare (r _ (keeps h (T i) (action i) b))
    rw [(T i).norm_map] at m
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith
  rw [averages_eq]
  constructor
  · rintro _ ⟨v,a,rfl⟩
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (compare (r v (subset_closure a)))
  intro c y
  have w : S ⊆ {x : H | c ≤ ‖x‖^2} := fun x t => y (mem_image_of_mem _ t)
  exact closure_minimal w (isClosed_le continuous_const (continuous_norm.pow _)) b

/-- In a simple occupied line the joint fixed space over the reals is
spanned by g and e = ig. The hidden translates are perpendicular to g.
The same conclusion holds under the displayed weaker assumption. -/
theorem read_square [CompleteSpace H] [Nonempty X] (h : X → H)
    (T : I → H ≃ₗᵢ[ℝ] H) (action : ∀ i x, T i (h x) ∈ range h)
    (g e : H) (unit : ‖e‖ = 1) (one : ∀ v, (∀ i, T i v = v) → ⟪g,v⟫_ℝ = 0 →
        ∃ a : ℝ, v = a • e) (zero : ∀ x, ⟪g,h x⟫_ℝ = 0)
    (c : ℝ) (coord : ∀ x, ⟪e,h x⟫_ℝ = c) : IsGLB (averages (kernel h)) (c^2) := by
  obtain ⟨u,b,s,v⟩ := minimum h T action
  obtain ⟨a,rfl⟩ := one u s (coordinates h g 0 zero u b)
  have p := coordinates h e c coord _ b
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] at p
  rw [norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs,p] at v
  exact v

end ModularTime.HiddenLine

