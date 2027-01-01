import GowdyGeometrySmooth
import GowdyModeCircle

/-! # Polarization of the exact metric primitive

The cross coefficient uses the same positive-time scalar reconstruction
as the vacuum calculation. All primitives vanish at (1,0).
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000

/-- A regular classical component. No charge restriction is imposed. -/
structure Wave where
  field : Field
  smooth : Smooth2 field
  solves : Solves field
  periodic : Periodic field

namespace Wave
variable (f g : Wave)

theorem add_t (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (f.field+g.field) p = (dt f.field + dt g.field) p :=
  ((f.smooth.regular.t p hp).add (g.smooth.regular.t p hp)).deriv

theorem add_x (p : ℝ × ℝ) (hp : 0 < p.1) :
    dx (f.field+g.field) p = (dx f.field + dx g.field) p :=
  ((f.smooth.regular.x p hp).add (g.smooth.regular.x p hp)).deriv

def plus : Wave where
  field := f.field + g.field
  smooth := ContDiffOn.add f.smooth g.smooth
  solves := by
    intro p hp
    have htt : dt (dt f.field + dt g.field) p = dt (dt f.field) p + dt (dt g.field) p :=
      ((f.smooth.regular.tt p hp).add (g.smooth.regular.tt p hp)).deriv
    have hxx : dx (dx f.field + dx g.field) p = dx (dx f.field) p + dx (dx g.field) p :=
      ((f.smooth.regular.xx p hp).add (g.smooth.regular.xx p hp)).deriv
    rw [wave, dt_congr (f.add_t g) p hp, dx_congr (f.add_x g) p hp, f.add_t g p hp,
      Pi.add_apply, htt, hxx]
    have e := f.solves p hp
    have d := g.solves p hp
    unfold wave at e d
    linear_combination e + d
  periodic := by
    intro t ht x
    simp only [Pi.add_apply, f.periodic t ht x, g.periodic t ht x]

def primitive := reconstruct f.field 0 1

theorem potential : Potential f.field f.primitive :=
  reconstruct_potential f.smooth f.solves zero_lt_one _

theorem primitive_smooth : Smooth2 f.primitive := f.potential.smooth f.smooth

def mix (p : ℝ × ℝ) :=
  ((f.plus g).primitive p - f.primitive p - g.primitive p) / 2

def rate (p : ℝ × ℝ) :=
  p.1/2 * (dt f.field p * dt g.field p + dx f.field p * dx g.field p)

def spatial (p : ℝ × ℝ) :=
  p.1/2 * (dt f.field p * dx g.field p + dx f.field p * dt g.field p)

theorem mix_base : f.mix g (1,0) = 0 := by
  simp [mix,primitive,reconstruct_base]

theorem mix_smooth : Smooth2 (f.mix g) :=
  (ContDiffOn.sub (ContDiffOn.sub (f.plus g).primitive_smooth f.primitive_smooth)
    g.primitive_smooth).div_const _

theorem mix_t (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun u => f.mix g (u,p.2)) (f.rate g p) p.1 := by
  convert ((((f.plus g).potential.t p hp).sub (f.potential.t p hp)).sub
    (g.potential.t p hp)).div_const 2 using 1
  simp only [rate, energy, plus, f.add_t g p hp, f.add_x g p hp, Pi.add_apply]
  ring

theorem mix_x (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasDerivAt (fun y => f.mix g (p.1,y)) (f.spatial g p) p.2 := by
  convert ((((f.plus g).potential.x p hp).sub (f.potential.x p hp)).sub
    (g.potential.x p hp)).div_const 2 using 1
  simp only [spatial, flux, plus, f.add_t g p hp, f.add_x g p hp, Pi.add_apply]
  ring

theorem rate_cont : ContinuousOn (f.rate g) halfPlane :=
  ((continuous_fst.div_const _).continuousOn).mul
    ((f.smooth.first_t.cont.mul g.smooth.first_t.cont).add
      (f.smooth.first_x.cont.mul g.smooth.first_x.cont))

theorem spatial_cont : ContinuousOn (f.spatial g) halfPlane :=
  ((continuous_fst.div_const _).continuousOn).mul
    ((f.smooth.first_t.cont.mul g.smooth.first_x.cont).add
      (f.smooth.first_x.cont.mul g.smooth.first_t.cont))

theorem jump_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    f.primitive (t,x+2*Real.pi) - f.primitive (t,x) = charge f.field 1 :=
  (jump_eq_charge f.smooth.regular f.primitive_smooth.regular
    (f.potential.reduced f.solves) f.periodic ht x).trans
      (charge_conserved f.smooth f.solves f.periodic zero_lt_one ht)

theorem mix_jump {t : ℝ} (ht : 0 < t) (x : ℝ) :
    f.mix g (t,x+2*Real.pi) - f.mix g (t,x) =
      f.mix g (1,2*Real.pi) - f.mix g (1,0) := by
  have d (a : Wave) := (a.jump_one ht x).trans (a.jump_one zero_lt_one 0).symm
  simp only [zero_add] at d
  unfold mix
  linear_combination (d (f.plus g) - d f - d g) / 2

#print axioms plus
#print axioms mix_t
#print axioms mix_x
#print axioms mix_jump
end Wave
end ADM.Gowdy.Back
