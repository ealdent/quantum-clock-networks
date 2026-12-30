import HalfLapseBase
import InvariantConformal

/-! # Conformal variations with local, field-dependent smearings

The variation of a density is its actual differential at the
configuration-dependent vector (2 f q, 0). Spatial derivatives of
the smearing are retained, including when the action is iterated.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000


def field (f : L) : J → L := pack (fun i j => 2 * f * metric.q i j, 0)

theorem read_field (z : Q) (f : L) :
    region.atPoint z (field f) = pack ((2 * region.read z f) • (g z).q, 0) := by
  funext j
  rcases j with _ | ⟨i,k⟩
  · exact map_zero (region.read z)
  · change region.read z (2 * f * metric.q i k) = 2 * region.read z f * (g z).q i k
    rw [map_mul,map_mul,map_ofNat,read_q]

theorem unpack_field (z : Q) (f : L) :
    unpack (project region.flip (region.atPoint z (field f))) =
      ((2 * region.read z f) • (g z).q, 0) := by
  rw [read_field,project_pack,unpack_pack]
  exact fun i j => congrArg ((2 * region.read z f) * ·) ((g z).sq i j)

def Z (f : L) : Derivation ℝ L L where
  toFun := region.along (field f)
  map_add' a b := region.extForm fun z => by
    rw [Region.read_along,Region.velocity_add,map_add,Region.read_along,Region.read_along]
  map_smul' r a := region.extForm fun z => by
    change region.read z (region.along (field f) (r • a)) =
      region.read z (r • region.along (field f) a)
    rw [Region.read_along,map_smul,Region.read_along,Algebra.smul_def r a,
      Region.velocity_mul]
    have he := region.velocity_real z (region.atPoint z (field f)) r
    unfold constR at he
    rw [he,zero_mul,zero_add,AlgHom.commutes,Algebra.smul_def]
  map_one_eq_zero' := region.extForm fun z => by
    change region.read z (region.along (field f) 1) = region.read z 0
    rw [Region.read_along,map_zero]
    have e := region.velocity_const z (region.atPoint z (field f)) 1
    rwa [map_one] at e
  leibniz' a b := region.extForm fun z => by
    change region.read z (region.along (field f) (a*b)) = region.read z
      (a * region.along (field f) b + b * region.along (field f) a)
    simp only [Region.read_along,Region.velocity_mul,map_add,map_mul]
    ring

theorem read_Z (z : Q) (f a : L) :
    region.read z (Z f a) = region.velocity z a (region.atPoint z (field f)) :=
  region.read_along z (field f) a

theorem Z_mul (f a b : L) : Z f (a*b) = Z f a * b + a * Z f b := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem Z_space (f a : L) (i : I) :
    Z f (region.space.d i a) = region.space.d i (Z f a) := by
  apply region.extForm
  intro z
  rw [read_Z,Region.velocity_space,Region.read_space,read_Z]

theorem Z_const (f : L) (c : ℝ) : Z f (constR L c) = 0 := by
  apply region.extForm
  intro z
  rw [read_Z,Region.velocity_real,map_zero]

theorem Z_q (f : L) (i j : I) : Z f (metric.q i j) = 2 * f * metric.q i j := by
  apply region.extForm
  intro z
  rw [read_Z,velocity_q,unpack_field,map_mul,map_mul,map_ofNat,read_q]
  rfl

theorem Z_scalar (f : L) : Z f scalar = 0 := by
  apply region.extForm
  intro z
  rw [read_Z,velocity_scalar,unpack_field,map_zero]

theorem Z_interaction (f : L) (u : Interaction) : Z f u.val = 0 := by
  apply region.extForm
  intro z
  rw [read_Z,u.field,← read_Z,Z_scalar,map_zero,mul_zero]

theorem dv_conformal {A : Type} [CommRing A] [Algebra ℝ A] {C : Chart A}
    (m : Metric C) (r : A) : m.dv (both m.b ((2*r) • m.q)) = 3 * r * m.v := by
  rw [Invariant.raised,Metric.dv,pair_mul,m.trace_dim]
  linear_combination (3 * r * m.v) * (two_half (R := A))

theorem Z_v (f : L) : Z f metric.v = 3 * f * metric.v := by
  apply region.extForm
  intro z
  rw [read_Z,velocity_v,unpack_field]
  dsimp only
  rw [dv_conformal,map_mul,map_mul,map_ofNat,read_v]

theorem Z_half (f : L) : Z f halfDensity = 3 * half L * f * halfDensity := by
  apply region.extForm
  intro z
  rw [read_Z,velocity_halfDensity,← read_Z,Z_v,halfWeight,halfDensity]
  simp only [map_mul,map_ofNat,half,AlgHom.commutes]
  ring

#print axioms read_Z
#print axioms Z_space
#print axioms Z_q
#print axioms Z_scalar
#print axioms Z_v
#print axioms Z_half
end ADM.Quantum.Conformal
