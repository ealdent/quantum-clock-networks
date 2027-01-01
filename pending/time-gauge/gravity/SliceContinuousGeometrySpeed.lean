import SliceContinuousGeometryBase
import SliceConeOblique
import SliceConeSplit

/-! # A common tilt, with its orientation fixed separately in each frame -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Cone Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {Ω : Type} [TopologicalSpace Ω]
variable {F : Ω → Frame} {z : Jet} {e : V} {l : Cov} {r : Tilt Ω}
  {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ} {t : ℝ} {f : Frame}

/-- Realization of the two abstract symbols by a fixed event, a shared
initial unit normal and the entire segment up to the selected tilt. -/
structure Tilt.Realizes (r : Tilt Ω) (F : Ω → Frame) (z : Jet) (e : V) (l : Cov) : Prop where
  base : z ∈ Multi.common F
  normal : ∀ ω, (F ω).n z = e
  initial : ∀ ω, r.m ω = l ((F ω).up z l)
  forward : 0 < r.t
  window : ∀ u ∈ Set.Icc 0 r.t, slant z e l u ∈ Multi.common F

/-- The nonnegative spatial symbol follows from the frame axioms. -/
theorem directional_pos (hz : z ∈ f.dom) (hl : l ≠ 0) : 0 < l (f.up z l) := by
  have hu : f.up z l ≠ 0 := by
    intro he
    apply hl
    ext x
    have hr := f.raise z hz l x
    rw [he,map_zero,map_zero,ContinuousLinearMap.zero_apply] at hr
    exact hr.symm
  rw [← f.raise z hz l]
  exact f.pos z hz _ hu

theorem directional_nonneg (hz : z ∈ f.dom) (l : Cov) : 0 ≤ l (f.up z l) := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (directional_pos hz hl).le

theorem normal_adapted (hz : z ∈ f.dom) (he : f.n z = e) :
    Adapted z e (pull f z) (timeForm f z) := by
  rw [← he]
  exact ⟨pull_space hz,pull_normal hz,timeForm_space hz,timeForm_normal hz⟩

/-- Each normal preserves its sign on the whole admissible line segment.
No continuity with respect to the external frame label is used. -/
theorem speed_pos (ha : Adapted z e π α) (he : f.n z = e) (ht : 0 < t)
    (ho : ∀ s ∈ Set.Icc 0 t, slant z e l s ∈ f.dom) :
    0 < speedAt f z e π α l t := by
  have hc : ContinuousOn (speedAt f z e π α l) (Set.Icc 0 t) := by
    intro s hs
    have hn : ContinuousAt (fun s => f.n (slant z e l s)) s :=
      (f.smoothAt (ho s hs)).continuousAt.comp (slant_continuous z e l).continuousAt
    exact ((α.continuous.continuousAt.comp hn).sub
      (continuousAt_id.mul ((l.comp π).continuous.continuousAt.comp hn))).continuousWithinAt
  by_contra! hn
  have h₀ : 0 ≤ speedAt f z e π α l 0 := by simp [he,ha.one]
  obtain ⟨s,hs,hz⟩ := intermediate_value_Icc' ht.le hc (show 0 ∈
    Set.Icc (speedAt f z e π α l t) (speedAt f z e π α l 0) from ⟨hn,h₀⟩)
  exact slant_ne ha (ho s hs) hz

theorem Tilt.Realizes.admissible (hr : r.Realizes F z e l) :
    slant z e l r.t ∈ Multi.common F :=
  hr.window _ ⟨hr.forward.le,le_rfl⟩

theorem Tilt.Realizes.adapted (hr : r.Realizes F z e l) (ω : Ω) :
    Adapted z e (pull (F ω) z) (timeForm (F ω) z) :=
  normal_adapted (hr.base ω) (hr.normal ω)

/-- The positive symbol f is exactly the conormal value at the tilted jet,
in every adapted coordinate system. -/
theorem Tilt.Realizes.speed (hr : r.Realizes F z e l) (ha : Adapted z e π α) (ω : Ω) :
    speedAt (F ω) z e π α l r.t = r.f ω := by
  have hp := speed_pos (f:=F ω) (l:=l) ha (hr.normal ω) hr.forward
    (fun s hs => hr.window s hs ω)
  have he : (speedAt (F ω) z e π α l r.t)^2 = (r.f ω)^2 := by
    rw [slant_square ha (hr.base ω) (hr.admissible ω),r.square,hr.initial,hr.normal,
      ha.one,ha.proj_e,map_zero,mul_zero,sub_zero,one_pow]
  exact (sq_eq_sq₀ hp.le (r.pos ω).le).mp he

theorem Tilt.Realizes.ratio (hr : r.Realizes F z e l) (ω η : Ω) :
    Sample.Binary.ratio (F η) (F ω) (slant z e l r.t) = r.f ω / r.f η := by
  rw [slant_ratio (hr.adapted η) (hr.admissible η),hr.speed (hr.adapted η),
    hr.speed (hr.adapted η)]

#print axioms directional_pos
#print axioms speed_pos
#print axioms Tilt.Realizes.speed
#print axioms Tilt.Realizes.ratio
end ADM.Slice.ContinuousMeter
