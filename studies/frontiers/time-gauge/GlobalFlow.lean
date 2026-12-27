import Frontiers.time_gauge.extensions.IntervalFlow

/-! Compatible compact-interval solutions give one solution on the
whole half-line. Attach the tangent line to the left of the initial
point solely to obtain the two-sided derivative at that point. -/
namespace SizeIVP
open Set Filter Metric Topology
open scoped NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : ℝ → E → E} {a b c : ℝ} {K : ℝ≥0} {y z : ℝ → E}

theorem restrict (h : works F a c y) (bc : b ≤ c) : works F a b y := by
  have sub := Icc_subset_Icc (le_refl a) bc
  exact fun s hs => (h s (sub hs)).mono sub

theorem agree (lip : ∀ t ∈ Icc a b, LipschitzWith K (F t))
    (h : works F a b y) (g : works F a b z) (e : y a = z a) :
    EqOn y z (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ)
    (fun t ht => (lip t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (g t ht).continuousWithinAt)
    (fun t ht => (g t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun _ _ => mem_univ _) e

theorem extend_left {x : E} (e : y a = x)
    (h : ∀ t, a ≤ t → HasDerivWithinAt y (F t (y t)) (Ici a) t) :
    ∃ w : ℝ → E, w a = x ∧ ∀ t, a ≤ t → HasDerivAt w (F t (w t)) t := by
  let l (t : ℝ) := x + (t-a) • F a x
  let w (t : ℝ) := if t < a then l t else y t
  have r (s : ℝ) (hs : a ≤ s) : w s = y s := if_neg (not_lt.mpr hs)
  have d (s : ℝ) (hs : a ≤ s) : HasDerivWithinAt w (F s (w s)) (Ici a) s := by
    rw [r s hs]
    exact (h s hs).congr_of_mem r hs
  refine ⟨w,(r a le_rfl).trans e,fun t ht => ?_⟩
  rcases ht.eq_or_lt with f|f
  · subst t
    have j : HasDerivAt l (F a x) a := by
      simpa [l] using (((hasDerivAt_id' a).sub_const a).smul_const (F a x)).const_add x
    have q : HasDerivWithinAt w (F a (w a)) (Iic a) a := by
      rw [r a le_rfl,e]
      apply j.hasDerivWithinAt.congr_of_mem _ (mem_Iic.mpr le_rfl)
      intro t ht
      rcases (mem_Iic.mp ht).eq_or_lt with f|f
      · subst t;simp [w,l,e]
      · exact if_pos f
    apply (q.union (d a le_rfl)).hasDerivAt
    simp
  exact (d t ht).hasDerivAt (Ici_mem_nhds f)

variable [CompleteSpace E]

theorem half_line
    (lip : ∀ b, a ≤ b → ∃ K : ℝ≥0, ∀ t ∈ Icc a b, LipschitzWith K (F t))
    (ct : ∀ x, ContinuousOn (fun t => F t x) (Ici a))
    (zero : ∀ t, a ≤ t → F t 0 = 0) (x : E) :
    ∃ w : ℝ → E, w a = x ∧ ∀ t, a ≤ t → HasDerivAt w (F t (w t)) t := by
  let edge (t : ℝ) := max t a + 1
  have bound (t : ℝ) : a ≤ edge t :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have more (t : ℝ) : t < edge t :=
    (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have sol (b : ℝ) : ∃ y, y a = x ∧ works F a (edge b) y := by
    obtain ⟨K,k⟩ := lip _ (bound b)
    exact interval (bound b) k (fun z => (ct z).mono Icc_subset_Ici_self)
      (fun t ht => zero t ht.1) x
  choose y init h using sol
  let g := fun t => y t t
  have eq (b : ℝ) : EqOn g (y b) (Icc a (edge b)) := by
    intro t ht
    obtain ⟨K,k⟩ := lip _ (le_min (bound t) (bound b))
    exact agree k (restrict (h t) (min_le_left _ _)) (restrict (h b) (min_le_right _ _))
      ((init t).trans (init b).symm) ⟨ht.1,le_min (more t).le ht.2⟩
  refine extend_left (y:=g) (init a) ?_
  intro t ht
  have z : t ∈ Icc a (edge t) := ⟨ht,(more t).le⟩
  have e := (h t t z).congr_of_mem (eq t) z
  apply e.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (more t))] with s hs he
  exact ⟨hs,le_of_lt he⟩

end
end SizeIVP
