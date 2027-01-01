import SliceMultiBase
import SliceBinaryGenSymbol

/-! # Tilting an arbitrary admissible immersion at a fixed event -/
noncomputable section
namespace ADM.Slice.Cone
open Filter
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {z : Jet} {e : V} {π : V →L[ℝ] X} {α : V →L[ℝ] ℝ}
  {f g : Frame} {l : Cov} {t : ℝ}

/-- A transverse vector and dual coordinates at the starting jet.
The time component and projection are shared by the whole family. -/
structure Adapted (z : Jet) (e : V) (π : V →L[ℝ] X) (α : V →L[ℝ] ℝ) : Prop where
  proj : ∀ x, π (z.2 x) = x
  proj_e : π e = 0
  ann : ∀ x, α (z.2 x) = 0
  one : α e = 1

/-- Change the tangent space along one transversal. -/
def slant (z : Jet) (e : V) (l : Cov) (t : ℝ) : Jet :=
  (z.1, z.2 + t • l.smulRight e)

/-- The signed speed with respect to the new conormal. -/
def speedAt (f : Frame) (z : Jet) (e : V) (π : V →L[ℝ] X) (α : V →L[ℝ] ℝ)
    (l : Cov) (t : ℝ) : ℝ :=
  (α - t • (l.comp π)) (f.n (slant z e l t))

@[simp] theorem slant_zero (z : Jet) (e : V) (l : Cov) : slant z e l 0 = z := by
  simp [slant]

theorem slant_apply (z : Jet) (e : V) (l : Cov) (t : ℝ) (v : X) :
    (slant z e l t).2 v = z.2 v + (t * l v) • e := by
  simp [slant,smul_smul]

theorem slant_continuous (z : Jet) (e : V) (l : Cov) : Continuous (slant z e l) :=
  continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))

@[simp] theorem speedAt_zero (f : Frame) (z : Jet) (e : V) (π : V →L[ℝ] X)
    (α : V →L[ℝ] ℝ) (l : Cov) :
    speedAt f z e π α l 0 = α (f.n z) := by simp [speedAt]

theorem Adapted.proj_slant (ha : Adapted z e π α) (l : Cov) (t : ℝ) (v : X) :
    π ((slant z e l t).2 v) = v := by
  simp [slant_apply, ha.proj, ha.proj_e]

theorem Adapted.conormal (ha : Adapted z e π α) (l : Cov) (t : ℝ) (v : X) :
    (α - t • (l.comp π)) ((slant z e l t).2 v) = 0 := by
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ha.proj_slant, slant_apply, map_add, ha.ann,
    map_smul, ha.one]
  simp

#print axioms slant_continuous
#print axioms Adapted.conormal
end ADM.Slice.Cone
