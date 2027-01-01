import SliceDirectDomain

/-! Uniform local control of symbolic coefficients over the compact frame band. -/
noncomputable section

namespace ADM.Slice.Direct
open Filter Set MeasureTheory
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {b : Bundle} {S : Finset X}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : P → Surface} {p : P}

/-- One Lipschitz constant and one plot neighborhood work throughout the
band. The history parameter is held fixed between the two evaluations. -/
theorem Symbolic.plot_bound {T : ℝ → Surface → ℂ} (ht : Symbolic b S T)
    (hy : Plot S Y p) (hg : Good b.patch S (Y p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 p, ∀ d ∈ b.K, ∀ x ∈ V, ∀ y ∈ V,
      ‖T d (Y x) - T d (Y y)‖ ≤ C * dist x y := by
  let F : ℝ × P → ℂ := fun u => T u.1 (Y u.2)
  have hj (a : ℝ) (ha : a ∈ b.K) : ContDiffAt ℝ ∞ F (a,p) := by
    have hp : Plot S (Y ∘ Prod.snd) (a,p) :=
      hy.comp (g := Prod.snd) (Eventually.of_forall fun _ => contDiffAt_snd)
    exact ht.joint hp hg (u := Prod.fst) ha (Eventually.of_forall fun _ => contDiffAt_fst)
  refine b.compact.induction_on (p := fun K =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 p, ∀ d ∈ K, ∀ x ∈ V, ∀ y ∈ V,
      ‖T d (Y x) - T d (Y y)‖ ≤ C * dist x y) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,univ,univ_mem,fun _ hd => False.elim hd⟩
  · rintro _ _ hs ⟨C,hC,V,hV,h⟩
    exact ⟨C,hC,V,hV,fun d hd => h d (hs hd)⟩
  · rintro _ _ ⟨C,hC,V,hV,h⟩ ⟨D,hD,W,hW,k⟩
    refine ⟨C+D,add_nonneg hC hD,V ∩ W,inter_mem hV hW,?_⟩
    intro d hd x hx y hy'
    rcases hd with hd|hd
    · exact (h d hd x hx.1 y hy'.1).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) dist_nonneg)
    · exact (k d hd x hx.2 y hy'.2).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) dist_nonneg)
  · intro a ha
    have hc : ContDiffAt ℝ 1 F (a,p) := (hj a ha).of_le (by simp)
    obtain ⟨C,W,hW,hl⟩ := hc.exists_lipschitzOnWith
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hW
    refine ⟨U,mem_nhdsWithin_of_mem_nhds hU,C,C.coe_nonneg,V,hV,?_⟩
    intro d hd x hx y hy'
    have he := hl.dist_le_mul (d,x) (hUV ⟨hd,hx⟩) (d,y) (hUV ⟨hd,hy'⟩)
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at he
    exact he

#print axioms Symbolic.plot_bound

end ADM.Slice.Direct
