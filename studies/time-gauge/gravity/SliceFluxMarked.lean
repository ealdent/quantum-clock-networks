import SliceFluxMarkedStep
import SliceFluxMarkedExact

/-! # The full lapse and shift commutator along exact moving marks -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

variable {W W' M N : R} {X Y : Vec R} {U A J U' A' J' : ℝ → R} {Z Z' : ℝ → Vec R}
  {ψ φ : ℝ → Point → Point}

/-- Differentiate the second spacetime direction at the moving image of
the mark, then antisymmetrize, with the M,X motion first. -/
theorem mixed_bracket (h : Spacelike T) (q : MarkedTangent T W W' M N X Y U A J Z)
    (p : MarkedTangent T W W' N M Y X U' A' J' Z')
    (hq : Tracks (velocity T W M X) ψ) (hp : Tracks (velocity T W N Y) φ)
    (x : Point) :
    HasDerivAt (fun s => readVector (spacetimeStep (U s) (A s) (J s) (Z s)) (ψ s x) -
      readVector (spacetimeStep (U' s) (A' s) (J' s) (Z' s)) (φ s x))
      (readVector (spacetimeStep T W (lapseBracket M N X Y) (shiftBracket T W M N X Y)) x) 0 := by
  have ht := (q.marked_time h hq x).fun_sub (p.marked_time h hp x)
  rw [← map_sub,mixed_time h] at ht
  have hs : HasDerivAt (fun s => valueAt (velocity (U s) (A s) (J s) (Z s)) (ψ s x) -
      valueAt (velocity (U' s) (A' s) (J' s) (Z' s)) (φ s x))
      (valueAt (velocity T W (lapseBracket M N X Y) (shiftBracket T W M N X Y)) x) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hv := (q.marked_space h hq x i).fun_sub (p.marked_space h hp x i)
    have he : nextV T W W' M N X Y i + adv (velocity T W M X) (velocity T W N Y i) -
        (nextV T W W' N M Y X i + adv (velocity T W N Y) (velocity T W M X i)) =
        velocity T W (lapseBracket M N X Y) (shiftBracket T W M N X Y) i := by
      rw [← nextV_sub h W W',Pi.add_apply,Pi.sub_apply]
      change _ = _ + (adv (velocity T W M X) (velocity T W N Y i) -
        adv (velocity T W N Y) (velocity T W M X i))
      abel
    rw [← map_sub,he] at hv
    exact hv
  exact ht.prodMk hs

theorem physical_marked (c : ℝ) (T M N : R) (X Y : Vec R) :
    MarkedTangent T (reciprocalScale c T) (reciprocalSlope c) M N X Y
      (deformHeight T (reciprocalScale c T) M)
      (fun s => reciprocalScale c (deformHeight T (reciprocalScale c T) M s))
      (pushScalar (velocity T (reciprocalScale c T) M X) N)
      (pushVector (velocity T (reciprocalScale c T) M X) Y) := by
  simp only [deformHeight,scale_line]
  exact exact_tangent T _ _ M N X Y

def secondMarked (c : ℝ) (T M N : R) (X Y : Vec R) (x : Point) (s : ℝ) :=
  let W := reciprocalScale c T
  let U := deformHeight T W M s
  let V := velocity T W M X
  readVector (spacetimeStep U (reciprocalScale c U) (pushScalar V N s) (pushVector V Y s))
    (mark (s • V) x)

/-- With the actual de Sitter scale, the lapse and shift on the right
are those of the hypersurface deformation algebra, simultaneously. -/
theorem physical_mixed_bracket (h : Spacelike T) (c : ℝ) (M N : R) (X Y : Vec R) (x : Point) :
    HasDerivAt (fun s => secondMarked c T M N X Y x s - secondMarked c T N M Y X x s)
      (readVector (spacetimeStep T (reciprocalScale c T)
        (lapseBracket M N X Y) (shiftBracket T (reciprocalScale c T) M N X Y)) x) 0 :=
  mixed_bracket h (physical_marked c T M N X Y) (physical_marked c T N M Y X)
    (line_motion _).tracks (line_motion _).tracks x

#print axioms mixed_bracket
#print axioms physical_marked
#print axioms physical_mixed_bracket
end ADM.Slice.GraphFlux.ProperNormal
