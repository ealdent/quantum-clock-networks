import ModularTime.AdjacentArc

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f : ℝ → X} {H : Subgroup (Perm X)}
  {r : ℝ} {u : Perm X}

def repeatArc (f : ℝ → X) (u : Perm X) (t : ℝ) : X :=
  (u ^ (⌊t⌋:ℤ)) (f (Int.fract t))

omit [MetricSpace X] in
theorem repeat_translate (f : ℝ → X) (u : Perm X) (n : ℤ) (s : ℝ) :
    repeatArc f u (n+s) = (u ^ n) (repeatArc f u s) := by
  simp only [repeatArc,Int.floor_intCast_add,Int.fract_intCast_add,zpow_add,Perm.mul_apply]

variable (d : Adjacent f u)
include d

theorem Adjacent.forward (h : r ∈ Icc (0:ℝ) 1) : repeatArc f u r = f r := by
  rcases h.2.eq_or_lt with e|e
  · rw [e]
    simpa [repeatArc] using d.shift
  simp only [repeatArc,Int.floor_eq_zero_iff.mpr (show r ∈ Ico 0 1 from ⟨h.1,e⟩),
    Int.fract_eq_self.mpr ⟨h.1,e⟩,zpow_zero,Perm.one_apply]

theorem Adjacent.back (h : r ∈ Icc (-1:ℝ) 0) : u (repeatArc f u r) = f (1+r) := by
  have e := repeat_translate f u 1 r
  rw [Int.cast_one,zpow_one,d.forward ⟨by linarith [h.1],by linarith [h.2]⟩] at e
  exact e.symm

theorem Adjacent.centre (h : u ∈ H) (k : Homogeneous H) :
    ContinuousOn (repeatArc f u) (Icc (-1) 1) := by
  have left : ContinuousOn (repeatArc f u) (Icc (-1) 0) := by
    apply ((k.isom _ (H.inv_mem h)).continuous.comp (d.cont.comp
      (continuous_const.add continuous_id : Continuous fun t : ℝ => 1+t))).continuousOn.congr
    intro t ht
    rw [comp_apply,comp_apply,← d.back ht,Perm.inv_apply_self]
  exact (left.union_of_isClosed (d.cont.continuousOn.congr (fun _ z => d.forward z))
    isClosed_Icc isClosed_Icc).mono Icc_subset_Icc_union_Icc

theorem Adjacent.two : InjOn (repeatArc f u) (Icc (-1) 1) := by
  have both (x y : ℝ) (hx : x ∈ Icc (-1) 0) (hy : y ∈ Icc 0 1)
      (j : repeatArc f u x = repeatArc f u y) : x = y := by
    have h : 1+x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    obtain ⟨l,r⟩ := d.joint y hy (1+x) h
      (by rw [← d.forward hy,← j,d.back hx])
    linarith
  rintro x ⟨l,r⟩ y ⟨p,q⟩ j
  rcases le_total x 0 with v|v <;> rcases le_total y 0 with w|w
  · have z := congrArg u j
    rw [d.back ⟨l,v⟩,d.back ⟨p,w⟩] at z
    exact add_left_cancel (d.inject ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ z)
  · exact both x y ⟨l,v⟩ ⟨w,q⟩ j
  · exact (both y x ⟨p,w⟩ ⟨v,r⟩ j.symm).symm
  rw [d.forward ⟨v,r⟩,d.forward ⟨w,q⟩] at j
  exact d.inject ⟨v,r⟩ ⟨w,q⟩ j
end
end ModularTime.Epoch
