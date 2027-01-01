import SliceAdmissibleTranslate

/-! # Joint continuity of the spatial metric from the normal derivative -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalAction
open ContinuousMeter Lorentz
variable {Ω : Type} [TopologicalSpace Ω] {F : Ω → Frame} {t : ℝ}
  (H : SmoothFamily F) (hc : ∀ x, jet (horizontal t) x ∈ Multi.common F)

theorem recover_induced {z : Jet} {f : Frame} (hz : z ∈ f.dom) :
    (f.up z).IsInvertible ∧ (f.up z).inverse = induced f.g z := by
  have hy : Spacelike f.g z := f.pos z hz
  have he : f.up z = Lorentz.up f.g z :=
    ContinuousLinearMap.ext fun l => ((Lorentz.up_eq hy l _).mpr fun x => (f.raise z hz l x).symm).symm
  rw [he, Lorentz.up]
  obtain ⟨e,he⟩ := invertible hy
  rw [← he,ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  exact ⟨⟨e.symm,rfl⟩,rfl⟩

include H hc

theorem horizontal_up :
    Continuous (fun p : Ω × X => (F p.1).up (jet (horizontal t) p.2)) := by
  let Z := fun p : Ω × X => (p.1,jet (horizontal t) p.2)
  have hZ : Continuous Z :=
    continuous_fst.prodMk (((horizontal_smooth t).continuous.prodMk
      ((horizontal_smooth t).continuous_fderiv (by simp))).comp continuous_snd)
  have hm : ∀ p, Z p ∈ univ ×ˢ Multi.common F := fun p => ⟨mem_univ _,hc _⟩
  have hn := H.normal.comp_continuous hZ hm
  have hd := H.derivative.comp_continuous hZ hm
  apply continuous_clm_apply.mpr
  intro l
  have he := hd.clm_apply ((continuous_const (y:=(0:V))).prodMk
    (((ContinuousLinearMap.smulRightL ℝ X V) l).continuous.comp hn))
  apply he.snd.congr
  intro p
  change (fderiv ℝ (F p.1).n (jet (horizontal t) p.2)
    (0,l.smulRight ((F p.1).n (jet (horizontal t) p.2)))).2 = _
  rw [(F p.1).dn_tilt (hc p.2 p.1)]
  exact congrArg Prod.snd (horizontal_space t p.2 _)

theorem horizontal_induced :
    Continuous (fun p : Ω × X => induced (F p.1).g (jet (horizontal t) p.2)) := by
  refine Continuous.congr (f := fun p : Ω × X =>
    ((F p.1).up (jet (horizontal t) p.2)).inverse) ?_ fun p => (recover_induced (hc p.2 p.1)).2
  rw [continuous_iff_continuousAt]
  intro p
  exact ((recover_induced (hc p.2 p.1)).1.contDiffAt_map_inverse (n:=1)).continuousAt.comp
    (f := fun q : Ω × X => (F q.1).up (jet (horizontal t) q.2)) (horizontal_up H hc).continuousAt

theorem horizontal_entry (v w : X) :
    Continuous (fun p : Ω × X => (F p.1).g (t,p.2) (0,v) (0,w)) := by
  apply (((horizontal_induced H hc).clm_apply (continuous_const (y:=v))).clm_apply
    (continuous_const (y:=w))).congr
  intro p
  rw [induced_apply,jet,horizontal_space,horizontal_space]
  rfl
#print axioms recover_induced
#print axioms horizontal_up
#print axioms horizontal_induced
#print axioms horizontal_entry

end LocalAction

end ADM.Slice
