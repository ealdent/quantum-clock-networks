import GowdyCrossGlueStrip

/-! # Continuation over the whole positive time axis

At each time t use the solution on the closed interval joining s and t.
Uniqueness makes this choice agree with one solution on any compact strip
after adjoining s. No limiting argument at the singular time is used.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable {l r s : ℝ} {u v : Bundle} {f : Profile}

theorem global_exists (localEx : LocalExistence) (uniq : Uniqueness) (est : Estimate)
    {s : ℝ} (hs : 0 < s) {f : Profile} (hf : Initial f) :
    ∃ u : Bundle, Global u ∧ Starts u s f := by
  have each (t : Ioi (0:ℝ)) : ∃ v : Bundle, Solves v (min s t.1) (max s t.1) ∧ Starts v s f :=
    strip_exists localEx est (lt_min hs t.2) ⟨min_le_left _ _,le_max_left _ _⟩ hf
  choose V hV hstart using each
  let u : Bundle := fun i p => if ht : 0 < p.1 then V ⟨p.1,ht⟩ i p else 0
  refine ⟨u,?_,?_⟩
  · intro l r hl hlr
    obtain ⟨w,hw,he⟩ := strip_exists localEx est (lt_min hl hs)
      (show s ∈ Icc (min l s) (max r s) from ⟨min_le_right _ _, le_max_right _ _⟩) hf
    apply (hw.restrict (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))).congr
    intro i t x ht
    have htp := hl.trans_le ht.1
    have hu : u i (t,x) = V ⟨t,htp⟩ i (t,x) := dif_pos htp
    have hsub : Icc (min s t) (max s t) ⊆ Icc (min l s) (max r s) :=
      Icc_subset_Icc (le_min (min_le_right _ _) ((min_le_left _ _).trans ht.1))
        (max_le (le_max_right _ _) (ht.2.trans (le_max_left _ _)))
    exact hu.trans (uniq (hV ⟨t,htp⟩) (hw.restrict hsub) (lt_min hs htp)
      (show s ∈ Icc (min s t) (max s t) from ⟨min_le_left _ _, le_max_left _ _⟩)
      (fun j y => (hstart ⟨t,htp⟩ j y).trans (he j y).symm)
      i t x ⟨min_le_right _ _, le_max_right _ _⟩)
  intro i x
  have hu : u i (s,x) = V ⟨s,hs⟩ i (s,x) := dif_pos hs
  exact hu.trans (hstart ⟨s,hs⟩ i x)

/-- Uniqueness is asserted only at strictly positive times. -/
theorem global_unique (uniq : Uniqueness) (hu : Global u) (hv : Global v)
    (hs : 0 < s) (he : Starts u s f) (hf : Starts v s f) (i : Face) (t x : ℝ) (ht : 0 < t) :
    u i (t,x) = v i (t,x) := by
  have hlo := lt_min hs ht
  have hle : min s t ≤ max s t := (min_le_left _ _).trans (le_max_left _ _)
  exact uniq (hu _ _ hlo hle) (hv _ _ hlo hle) hlo
    (show s ∈ Icc (min s t) (max s t) from ⟨min_le_left _ _,le_max_left _ _⟩)
    (fun j y => (he j y).trans (hf j y).symm) i t x ⟨min_le_right _ _,le_max_right _ _⟩

#print axioms global_exists
#print axioms global_unique

end ADM.Gowdy.Cross.Char
