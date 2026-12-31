import SliceSignedPlaneBase
import SliceSignedSelect

/-! # Projective translation of signed normal speeds -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (p : Plane Ω) (l : (ℝ × ℝ) →L[ℝ] ℝ)

/-- Moving the origin of the characteristic speeds by a linear form. -/
def Plane.shift : Plane Ω where
  r := p.r
  ne := p.ne
  c := p.c + l.smulRight (1 : C(Ω,ℝ))
  M := p.M
  symm := p.symm
  pos := p.pos

theorem Plane.shift_c (v : ℝ × ℝ) (ξ : Ω) :
    (p.shift l).c v ξ = p.c v ξ + l v := by
  simp [Plane.shift]

theorem Plane.shift_Q {k : ℝ} {x y : ℝ × ℝ} (hx : x = k • y) (hk : 1 - l x = k)
    (ξ : Ω) : (p.shift l).Q x ξ = k^2 * p.Q y ξ := by
  rw [Plane.Q_apply, Plane.shift_c, Plane.Q_apply]
  change (1 - (p.c x ξ + l x))^2 - p.M x x ξ = _
  have hl : l x = 1-k := by linarith
  rw [hl,hx]
  simp only [map_smul,ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

theorem Plane.shift_d {k : ℝ} {x y : ℝ × ℝ} (hx : x = k • y) (hk : 1 - l x = k)
    (hp : 0 < k) : (p.shift l).d x = k • p.d y := by
  ext ξ
  rw [Plane.d_apply, p.shift_Q l hx hk, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hp.le, ContinuousMap.smul_apply, Plane.d_apply, smul_eq_mul]
  change p.r ξ * _ = _
  ring

theorem Plane.shift_B {k : ℝ} {x y : ℝ × ℝ} (hx : x = k • y) (hk : 1 - l x = k)
    (v : ℝ × ℝ) (ξ : Ω) :
    (p.shift l).B x v ξ = k * (p.B y (v + l v • y) ξ + l v*p.Q y ξ) := by
  rw [Plane.B_apply, Plane.B_apply, Plane.shift_c, Plane.shift_c, Plane.Q_apply]
  change (1 - (p.c x ξ + l x)) * (p.c v ξ + l v) + p.M x v ξ = _
  have hl : l x = 1-k := by linarith
  rw [hl,hx]
  simp only [map_add, map_smul, ContinuousLinearMap.smul_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  ring
#print axioms Plane.shift_c
#print axioms Plane.shift_Q
#print axioms Plane.shift_d
#print axioms Plane.shift_B

end Signed

end ADM.Slice
