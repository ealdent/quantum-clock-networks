import GowdyCrossCauchy

/-! # Characteristic data and gluing on adjoining strips

At a common endpoint the two traces determine the same right-hand side.
The one-sided characteristic derivatives therefore combine there, even
when one of the two intervals is a singleton.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter Set Real
open scoped Topology
set_option maxHeartbeats 780000
set_option maxRecDepth 2600

variable {l r s a b : ℝ} {u v : Bundle} {f : Profile}

/-- A continuous periodic profile is bounded uniformly over all four faces. -/
theorem Initial.bounded (hf : Initial f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i x, |f i x| ≤ B := by
  choose M hM using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := 2*π)).exists_bound_of_continuousOn
    (hf.1 i).continuousOn
  obtain ⟨B,hB⟩ := Finite.bddAbove_range M
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro i x
  obtain ⟨y,hy,he⟩ := (hf.2 i).exists_mem_Ico₀ Real.two_pi_pos x
  rw [he,← Real.norm_eq_abs]
  exact (hM i y ⟨hy.1,hy.2.le⟩).trans ((hB (mem_range_self i)).trans (le_max_left _ _))

def slice (u : Bundle) (s : ℝ) : Profile := fun i x => u i (s,x)

theorem Solves.initial (hu : Solves u l r) (hs : s ∈ Icc l r) : Initial (slice u s) := by
  refine ⟨fun i => ?_,fun i => hu.periodic i s hs⟩
  exact (hu.cont i).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hs,mem_univ _⟩)

theorem Solves.restrict (hu : Solves u l r) (h : Icc a b ⊆ Icc l r) : Solves u a b where
  cont i := (hu.cont i).mono (fun _ hp => ⟨h hp.1,hp.2⟩)
  periodic i t ht := hu.periodic i t (h ht)
  advect i t x ht := (hu.advect i t x (h ht)).mono h

theorem Solves.congr (hu : Solves u l r)
    (h : ∀ i t x, t ∈ Icc l r → v i (t,x) = u i (t,x)) : Solves v l r where
  cont i := (hu.cont i).congr fun p hp => h i p.1 p.2 hp.1
  periodic i t ht := by
    have he : (fun x => v i (t,x)) = fun x => u i (t,x) := funext fun x => h i t x ht
    rw [he]
    exact hu.periodic i t ht
  advect i t x ht := by
    have he : value v t x = value u t x := funext fun j => h j t x ht
    rw [he]
    exact (hu.advect i t x ht).congr (fun b hb => h i b _ hb) (h i t _ ht)

theorem Solves.join (hu : Solves u l s) (hv : Solves u s r) (hl : l ≤ s) (hr : s ≤ r) :
    Solves u l r where
  cont i := by
    rw [← Icc_union_Icc_eq_Icc hl hr,union_prod]
    exact (hu.cont i).union_of_isClosed (hv.cont i) (isClosed_Icc.prod isClosed_univ)
      (isClosed_Icc.prod isClosed_univ)
  periodic i t ht := by
    rcases le_total t s with h|h
    · exact hu.periodic i t ⟨ht.1,h⟩
    exact hv.periodic i t ⟨h,ht.2⟩
  advect i t x ht := by
    rcases lt_trichotomy t s with h|rfl|h
    · apply (hu.advect i t x ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy hys
      exact ⟨hy.1,le_of_lt hys⟩
    · rw [← Icc_union_Icc_eq_Icc hl hr]
      exact (hu.advect i t x ⟨hl,le_rfl⟩).union (hv.advect i t x ⟨le_rfl,hr⟩)
    apply (hv.advect i t x ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy hsy
    exact ⟨le_of_lt hsy,hy.2⟩

def glue (u v : Bundle) (s : ℝ) : Bundle :=
  fun i p => if p.1 ≤ s then u i p else v i p

theorem glue_left (u v : Bundle) {t : ℝ} (ht : t ≤ s) (i : Face) (x : ℝ) :
    glue u v s i (t,x) = u i (t,x) := if_pos ht

theorem glue_right (he : ∀ i x, u i (s,x) = v i (s,x)) {t : ℝ} (ht : s ≤ t)
    (i : Face) (x : ℝ) : glue u v s i (t,x) = v i (t,x) := by
  rcases ht.eq_or_lt with rfl|h
  · exact (glue_left _ _ le_rfl i x).trans (he i x)
  exact if_neg h.not_ge

theorem Solves.glue (hu : Solves u l s) (hv : Solves v s r) (hl : l ≤ s) (hr : s ≤ r)
    (he : ∀ i x, u i (s,x) = v i (s,x)) : Solves (glue u v s) l r :=
  Solves.join (hu.congr (fun i _ x ht => glue_left u v ht.2 i x))
    (hv.congr (fun i _ x ht => glue_right he ht.1 i x)) hl hr

#print axioms Initial.bounded
#print axioms slice
#print axioms Solves.initial
#print axioms Solves.restrict
#print axioms Solves.congr
#print axioms Solves.join
#print axioms glue
#print axioms glue_left
#print axioms glue_right
#print axioms Solves.glue

end ADM.Gowdy.Cross.Char
