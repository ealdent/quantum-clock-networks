import ModularTime.AreaAllocMixture

/-! Strict decrease of the combined budget up to and including the endpoints,
from a support inequality at every interior speed. No differentiability of the optimum. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {T : ℝ} {f : ℝ → ℝ}

def Supported (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ x ∈ Ioo (0:ℝ) T, ∃ a : ℝ, 0 < a ∧ 1 < a*sin x ∧
    ∀ y ∈ Icc (0:ℝ) T, f x-x+a*(cos y-cos x) ≤ f y-y

theorem earlier (hs : Supported f T) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y < T) : ∃ z ∈ Icc x y, f y < f z := by
  obtain ⟨a,ha,hg,hl⟩ := hs y ⟨hx.trans_lt hxy,hy⟩
  let t := min (y-x) ((a*sin y-1)/a)
  have ht : 0 < t := lt_min (sub_pos.mpr hxy) (div_pos (sub_pos.mpr hg) ha)
  have h₁ : t ≤ y-x := min_le_left _ _
  have h₂ : t*a ≤ a*sin y-1 := (le_div_iff₀ ha).mp (min_le_right _ _)
  have h₃ : x ≤ y-t := by linarith only [h₁]
  refine ⟨y-t,⟨h₃,sub_le_self _ ht.le⟩,?_⟩
  have h₄ := hl (y-t) ⟨hx.trans h₃,(sub_le_self _ ht.le).trans hy.le⟩
  have h₅ := mul_le_mul_of_nonneg_left (lower_cos y (-t)) ha.le
  rw [← sub_eq_add_neg] at h₅
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h₂ ht.le,
    mul_pos ha (sq_pos_of_pos ht)]

theorem before_end (hs : Supported f T) (hc : ContinuousOn f (Icc 0 T))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < T) : f y < f x := by
  have hi : Icc x y ⊆ Icc (0:ℝ) T := Icc_subset_Icc hx hy.le
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le) (hc.mono hi)
  rw [isMaxOn_iff] at hmax
  have he : x=m := by
    by_contra hne
    obtain ⟨z,hz,hz'⟩ := earlier hs hx (hm.1.lt_of_ne hne) (hm.2.trans_lt hy)
    exact hz'.not_ge (hmax z ⟨hz.1,hz.2.trans hm.2⟩)
  obtain ⟨z,hz,hz'⟩ := earlier hs hx hxy hy
  exact hz'.trans_le (he.symm ▸ hmax z hz)

theorem total_strict (hs : Supported f T) (hc : ContinuousOn f (Icc 0 T)) :
    StrictAntiOn f (Icc 0 T) := by
  intro x hx y hy h
  obtain ⟨z,hxz,hzy⟩ := exists_between h
  have hz := hx.1.trans hxz.le
  refine lt_of_le_of_lt ?_ (before_end hs hc hx.1 hxz (hzy.trans_le hy.2))
  have hc' : y ∈ closure (Ioo z y) := by
    rw [closure_Ioo hzy.ne]
    exact right_mem_Icc.mpr hzy.le
  apply ContinuousWithinAt.closure_le (g := fun _ => f z) hc'
    ((hc y hy).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc hz hy.2)))
    continuousWithinAt_const
  intro w hw
  exact (before_end hs hc hz hw.1 (hw.2.trans_le hy.2)).le

end ModularTime.Gowdy.HistoryReader.Allocation
