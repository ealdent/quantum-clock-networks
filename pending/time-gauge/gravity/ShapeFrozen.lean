import ShapeScale

/-! The infinitesimal cancellation integrates along actual smooth positive
metrics. No unproved transformation law for the Cotton tensor is needed. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

open Half (Positive)
open scoped Topology
open Filter Set

private theorem along_scale (z : Q) {f : R} (hf : Positive f) (x : Point)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => eval x (region.read (region.move z (scale z (f-1)) s) fourth))
      0 t := by
  let v := scale z (f-1)
  let y := conformal z (segment_pos hf ht)
  have hz : region.velocity y fourth v = 0 := by
    obtain ⟨b,he⟩ := relative_tangent z (segment_pos hf ht)
    exact (congrArg (region.velocity y fourth) he).trans (scale_fourth y b)
  have d := ((region.jet y fourth v).base.pointwise x).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [hz,map_zero,zero_mul] at d
  apply d.congr_of_eventuallyEq
  have hn : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (continuousAt_id (x := t)).sub_const t
  filter_upwards [hn.eventually (region.near y.val y.property v)] with s hs
  have he : z.val + s • project region.flip v = y.val + (s-t) • project region.flip v := by
    have e : z.val + t • project region.flip v = y.val := scale_line z (segment_pos hf ht)
    rw [← e,_root_.sub_smul s t (project region.flip v)]
    abel
  have hy : region.move z v s = region.move y v (s-t) := by
    apply Subtype.ext
    have ha : z.val + s • project region.flip v ∈ region.carrier := he.symm ▸ hs
    rw [Region.move,dif_pos ha,Region.move,dif_pos hs]
    exact he
  exact congrArg (fun q => eval x (region.read q fourth)) hy

theorem conformal_fourth (z : Q) {f : R} (hf : Positive f) :
    region.read (conformal z hf) fourth = region.read z fourth := by
  apply eval_ext
  intro x
  let F := fun s => eval x (region.read (region.move z (scale z (f-1)) s) fourth)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F 0 t := along_scale z hf x t ht
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  simp only [F,sub_zero,div_one,move_end z hf,Region.start] at he
  exact sub_eq_zero.mp he.symm

theorem shape_fourth {y z : Q} {f : R} (hf : Positive f) (h : (g y).q = f • (g z).q) :
    region.read y fourth = region.read z fourth :=
  (fourth_metric (z := conformal z hf) h).trans (conformal_fourth z hf)

theorem regular_iff {y z : Q} {f : R} (hf : Positive f) (h : (g y).q = f • (g z).q) :
    Regular y ↔ Regular z := by simp only [Regular,shape_fourth hf h]

theorem conformally_flat_zero (z : Q) {f : R} (hf : Positive f) (h : (g z).q = f • delta) :
    region.read z fourth = 0 :=
  (shape_fourth (z := flat 0) hf h).trans (flat_fourth 0)

#print axioms conformal_fourth
#print axioms shape_fourth
#print axioms regular_iff
#print axioms conformally_flat_zero
end ADM.Quantum.ShapeTime
