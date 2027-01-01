import OscillatorCovariance
import OscillatorRotate

/-! # Fock lift of all local clock rotations on smooth polynomial vectors -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open Axis

def create (c h f : R) : Module.End ℂ P := rise (c*f) + Complex.I • rise (h*f)
def destroy (c h f : R) : Module.End ℂ P := d (c*f) - Complex.I • d (h*f)

theorem create_form (c h f : R) (p q : P) :
    form (create c h f p) q = form p (destroy c h f q) := by
  simp only [create,destroy,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_smulₛₗ form,Complex.conj_I,map_sub,map_smul,rise_form]
  module

theorem create_swap (c h f : R) (p q : P) :
    form p (create c h f q) = form (destroy c h f p) q := by
  simp only [create,destroy,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_smulₛₗ form,Complex.conj_I,map_sub,map_smul,rise_swap]
  module

theorem destroy_lit (c h f : R) (z : ℂ) : destroy c h f (lit z) = 0 := by
  rw [destroy,LinearMap.sub_apply,LinearMap.smul_apply,d_lit,d_lit,smul_zero,sub_zero]

theorem create_cross {c h : R} (e : c^2+h^2=1) (f g : R) (p : P) :
    destroy c h f (create c h g p) = B g f • p + create c h g (destroy c h f p) := by
  have hn : B (c*g) (c*f) + B (h*g) (h*f) = B g f := by
    rw [B_mul,B_mul,←B_add,←mul_assoc,←mul_assoc,←add_mul,←sq,←sq,e,one_mul]
  have hk : B (c*g) (h*f) = B (h*g) (c*f) := by rw [B_mul,B_mul,mul_left_comm c h]
  simp only [create,destroy,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,cross,hk,←hn]
  simp only [smul_add,smul_sub,smul_smul Complex.I Complex.I,Complex.I_mul_I]
  module

/-- Pointwise complex multiplication by c+i h on each creation label. -/
inductive Rotates (c h : R) : P → P → Prop
  | const (z : ℂ) : Rotates c h (lit z) (lit z)
  | add {p u q v} : Rotates c h p u → Rotates c h q v → Rotates c h (p+q) (u+v)
  | scale (a : ℂ) {p u} : Rotates c h p u → Rotates c h (a • p) (a • u)
  | up (f : R) {p u} : Rotates c h p u → Rotates c h (rise f p) (create c h f u)

namespace Rotates

variable {c h : R} {p q u v : P}

theorem total (c h : R) (p : P) : ∃ u, Rotates c h p u := by
  induction p using creation_induction with
  | const z => exact ⟨_,.const z⟩
  | add p q ih ik => exact ⟨_,ih.choose_spec.add ik.choose_spec⟩
  | scale a p ih => exact ⟨_,.scale a ih.choose_spec⟩
  | step f p ih => exact ⟨_,.up f ih.choose_spec⟩

theorem down (hp : Rotates c h p u) (e : c^2+h^2=1) (f : R) :
    Rotates c h (d f p) (destroy c h f u) := by
  induction hp with
  | const z => rw [d_lit,destroy_lit]; exact .const 0
  | add _ _ ih ik => rw [map_add,map_add]; exact ih.add ik
  | scale a _ ih => rw [map_smul,map_smul]; exact .scale a ih
  | up g hp ih => rw [cross,create_cross e]; exact Rotates.add (.scale _ hp) (.up _ ih)

theorem constant (hp : Rotates c h p u) (z : ℂ) : form (lit z) u = form (lit z) p := by
  induction hp with
  | const _ => rfl
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | scale _ _ ih => rw [map_smul,map_smul,ih]
  | up _ _ _ => rw [create_swap,rise_swap,destroy_lit,d_lit,map_zero form,LinearMap.zero_apply,LinearMap.zero_apply]

theorem isometry (hp : Rotates c h p u) (hq : Rotates c h q v) (e : c^2+h^2=1) :
    form u v = form p q := by
  induction hp generalizing q v with
  | const z => exact hq.constant z
  | add _ _ ih ik => simp only [map_add,LinearMap.add_apply,ih hq,ik hq]
  | scale _ _ ih => simp only [map_smulₛₗ form,LinearMap.smul_apply,ih hq]
  | up f _ ih => rw [create_form,rise_form,ih (hq.down e f)]

theorem unique (hp : Rotates c h p u) (hq : Rotates c h p v) (e : c^2+h^2=1) : u = v := by
  apply sub_eq_zero.mp
  rw [←form_definite,map_sub form,LinearMap.sub_apply,map_sub,map_sub,hp.isometry hp e,
    hp.isometry hq e,hq.isometry hp e,hq.isometry hq e,sub_self]

end Rotates

def spin (L : R) : Module.End ℂ P where
  toFun p := (Rotates.total (cosProfile L) (sinProfile L) p).choose
  map_add' p q := (Rotates.total _ _ _).choose_spec.unique
    ((Rotates.total _ _ p).choose_spec.add (Rotates.total _ _ q).choose_spec) (circle L)
  map_smul' a p := (Rotates.total _ _ _).choose_spec.unique
    (.scale a (Rotates.total _ _ p).choose_spec) (circle L)

theorem spin_spec (L : R) (p : P) :
    Rotates (cosProfile L) (sinProfile L) p (spin L p) :=
  (Rotates.total _ _ p).choose_spec

theorem spin_lit (L : R) (z : ℂ) : spin L (lit z) = lit z :=
  (spin_spec L _).unique (.const z) (circle L)

theorem spin_rise (L f : R) (p : P) :
    spin L (rise f p) = rise (cosProfile L*f) (spin L p) +
      Complex.I • rise (sinProfile L*f) (spin L p) :=
  (spin_spec L _).unique (.up f (spin_spec L p)) (circle L)

theorem spin_down (L f : R) (p : P) :
    spin L (d f p) = d (cosProfile L*f) (spin L p) -
      Complex.I • d (sinProfile L*f) (spin L p) :=
  (spin_spec L _).unique ((spin_spec L p).down (circle L) f) (circle L)

theorem spin_form (L : R) (p q : P) : form (spin L p) (spin L q) = form p q :=
  (spin_spec L p).isometry (spin_spec L q) (circle L)

#print axioms create_cross
#print axioms Rotates.isometry
#print axioms spin_rise
#print axioms spin_down
#print axioms spin_form
end ADM.Quantum.HalfFock.Oscillator
