import SliceLorentzProjection

/-! # A smooth oriented frame from ambient metric data -/
noncomputable section
namespace ADM.Slice.Lorentz
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Unit normal and index-raising map obtained directly from the metric.
Only the *ambient* data are given as smooth fields. -/
def fromField (g : Metric) (O : Set V) (T : V → V) (ho : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hs : ∀ p ∈ O, ∀ v w : V, g p v w = g p w v)
    (ht : ContDiffOn ℝ ∞ T O) : Frame where
  dom := locus g O T
  isOpen := isOpen_locus ho hg ht
  g := g
  n := normal g T
  up := up g
  smooth := fun _ h => (normal_smooth (hg.contDiffAt (ho.mem_nhds h.1))
    (ht.contDiffAt (ho.mem_nhds h.1)) h.2.1 h.2.2).contDiffWithinAt
  smoothUp := fun _ h => (up_smooth (hg.contDiffAt (ho.mem_nhds h.1)) h.2.1).contDiffWithinAt
  sym := fun _ h => hs _ h.1
  unit := fun _ h => unit h.2.2
  orth := fun _ h => orth h.2.1 T
  pos := fun _ h => h.2.1
  raise := fun _ h => up_apply h.2.1

/-- Fixed ambient time direction. It need not be timelike everywhere. -/
def frame (g : Metric) (O : Set V) (T : V) (ho : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) (hs : ∀ p ∈ O, ∀ v w : V, g p v w = g p w v) : Frame :=
  fromField g O (fun _ => T) ho hg hs contDiffOn_const

variable {g : Metric} {O : Set V} {z : Jet} {T : V → V}

theorem projection_length (hq : Spacelike g z)
    (hs : ∀ v w : V, g z.1 v w = g z.1 w v) (T : V → V) :
    lengthSq g T z = -g z.1 (T z.1) (T z.1) +
      induced g z (parallel g z (T z.1)) (parallel g z (T z.1)) := by
  let v := T z.1
  let u := z.2 (parallel g z v)
  have he : g z.1 v u - g z.1 u u = 0 := by
    have h := residual_orth hq v (parallel g z v)
    rw [residual,map_sub,ContinuousLinearMap.sub_apply] at h
    exact h
  change -g z.1 (v-u) (v-u) = -g z.1 v v + g z.1 u u
  simp only [map_sub,ContinuousLinearMap.sub_apply,hs u v]
  linarith

theorem timelike (hq : Spacelike g z)
    (hs : ∀ v w : V, g z.1 v w = g z.1 w v)
    (ht : g z.1 (T z.1) (T z.1) < 0) : 0 < lengthSq g T z := by
  rw [projection_length hq hs]
  apply add_pos_of_pos_of_nonneg (neg_pos.mpr ht)
  by_cases h : parallel g z (T z.1) = 0
  · rw [h,map_zero]
  · exact (hq _ h).le

theorem mem_of_timelike {T : V} {ho : IsOpen O} {hg : ContDiffOn ℝ ∞ g O}
    {hs : ∀ p ∈ O, ∀ v w : V, g p v w = g p w v}
    (hp : z.1 ∈ O) (hq : Spacelike g z) (ht : g z.1 T T < 0) :
    z ∈ (frame g O T ho hg hs).dom :=
  ⟨hp,hq,timelike (T := fun _ => T) hq (hs _ hp) ht⟩

#print axioms fromField
#print axioms frame
#print axioms mem_of_timelike

end ADM.Slice.Lorentz
