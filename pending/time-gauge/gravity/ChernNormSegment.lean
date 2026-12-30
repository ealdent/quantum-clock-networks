import ChernFamily
import ADMSylvester
import Mathlib.Data.Real.StarOrdered
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A nonzero momentum somewhere on a metric segment

The full cone of positive metrics is convex. The real mean value
theorem on its straight segments tests actual directional derivatives.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 940000

open Filter Set
open scoped Topology Matrix

private theorem projected (z : Q) : project region.flip z.val = z.val :=
  (project_iff z.val).mpr (admissible z).1

private theorem segment_mem (z w : Q) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    z.val + t • project region.flip (w.val - z.val) ∈ region.carrier := by
  rw [map_sub, projected, projected]
  apply (admissible_iff _).mpr
  intro x
  have e : atPoint (unpack (z.val + t • (w.val - z.val))).1 x =
      (1-t) • atPoint (g z).q x + t • atPoint (g w).q x := by
    ext i j
    change eval x ((g z).q i j + t • ((g w).q i j - (g z).q i j)) =
      (1-t) * eval x ((g z).q i j) + t * eval x ((g w).q i j)
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    ring
  rw [e]
  rcases ht.1.eq_or_lt with e0|h0
  · rw [← e0, sub_zero, one_smul, zero_smul, add_zero]
    exact positive_definite z x
  rcases ht.2.eq_or_lt with e1|h1
  · rw [e1, sub_self, zero_smul, one_smul, zero_add]
    exact positive_definite w x
  exact ((positive_definite z x).smul (sub_pos.mpr h1)).add ((positive_definite w x).smul h0)

private theorem segment_at (z w : Q) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (region.move z (w.val-z.val) t).val = z.val + t • project region.flip (w.val-z.val) := by
  rw [Region.move, dif_pos (segment_mem z w t ht)]

private theorem segment_end (z w : Q) : region.move z (w.val-z.val) 1 = w := by
  apply Subtype.ext
  rw [segment_at z w 1 (right_mem_Icc.mpr zero_le_one), one_smul, map_sub, projected, projected]
  abel

private theorem segment_deriv (z w : Q) (a : L) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun s => region.calculus.value (region.move z (w.val-z.val) s) a)
      (pairing (region.mom (region.move z (w.val-z.val) t) a) (w.val-z.val)) t := by
  let v := w.val-z.val
  let y := region.move z v t
  have d := (region.calculus.dval y v a).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [mul_one] at d
  apply d.congr_of_eventuallyEq
  have htend : Tendsto (fun s : ℝ => s-t) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq, sub_self] using (continuousAt_id (x := t)).sub_const t
  filter_upwards [htend.eventually (region.near y.val y.property v)] with s hs
  have he : z.val + s • project region.flip v = y.val + (s-t) • project region.flip v := by
    rw [show y.val = _ from segment_at z w t ht, show w.val-z.val = v from rfl,
      _root_.sub_smul s t (project region.flip v)]
    abel
  have hy : region.move z v s = region.move y v (s-t) := by
    apply Subtype.ext
    have hz : z.val + s • project region.flip v ∈ region.carrier := he.symm ▸ hs
    rw [Region.move, dif_pos hz, Region.move, dif_pos hs]
    exact he
  exact congrArg (fun q => region.calculus.value q a) hy

/-- The endpoint difference is a tested momentum at an interior point. -/
theorem mean_momentum (z w : Q) (a : L) :
    ∃ y : Q, pairing (region.mom y a) (w.val-z.val) =
      region.calculus.value w a - region.calculus.value z a := by
  let f := fun t => region.calculus.value (region.move z (w.val-z.val) t) a
  let df := fun t => pairing (region.mom (region.move z (w.val-z.val) t) a) (w.val-z.val)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f (df t) t := segment_deriv z w a t ht
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  simp only [f, sub_zero, div_one, segment_end, Region.start] at he
  exact ⟨_,he⟩

theorem momentum_nonzero : ∃ z : Q, region.mom z label ≠ 0 := by
  obtain ⟨z,hz⟩ := surjective 0
  obtain ⟨w,hw⟩ := surjective 1
  change region.calculus.value z label = 0 at hz
  change region.calculus.value w label = 1 at hw
  obtain ⟨y,he⟩ := mean_momentum z w label
  refine ⟨y,?_⟩
  intro hy
  rw [hy, map_zero, LinearMap.zero_apply, hw, hz, sub_zero] at he
  exact zero_ne_one he

#print axioms mean_momentum
#print axioms momentum_nonzero
end ADM.Quantum.Chern
