import GravStationarySpatial

/-! # The actual normal pair and induced metric-dependent structure shift -/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

open Half (halfK halfH shiftBy)
variable (u : Interaction) (r : Critical u) (N M : R)

def kinetic {u : Interaction} (N : R) (p : Test u) : Test u :=
  ⟨halfK N p.val,(lowering u).kinetic_mem N p⟩

theorem normal_value (p : Test u) : halfH u 0 N p.val =
    (kinetic N p + (Weight.insert (low u (Half.subleading_low N)) p +
      Weight.insert (energy u N) p)).val := by
  rw [Half.halfH_base,LinearMap.add_apply,← waveMul_atom,Stationary.split_potential]
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_add,Pi.add_apply,waveMul_apply,insert_val,mult_apply,
    atom_apply,kinetic,add_mul]

theorem normal_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    halfH u 0 N p ∈ domain (Admits u) := by
  rw [normal_value u N ⟨p,hp⟩]
  exact Subtype.property _

def normalOp (N : R) : Module.End ℂ (Test u) :=
  (halfH u 0 N).restrict (p := domain (Admits u)) (normal_mem u N)

theorem split_normal (p : Test u) : normalOp u N p =
    kinetic N p + (Weight.insert (low u (Half.subleading_low N)) p +
      Weight.insert (energy u N) p) := Subtype.ext (normal_value u N p)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Normal {u : Interaction} (J : Test u →ₗ[ℂ] E) : Prop :=
  ∀ N p, J (normalOp u N p) = 0

theorem visible {J : Test u →ₗ[ℂ] E} (hd : Drops J) (p : Test u) :
    J (normalOp u N p) = J (Weight.insert (energy u N) p) := by
  obtain ⟨x,e,hx⟩ := (lowering u).kinetic_silent N p J hd
  have e' : kinetic N p = x := Subtype.ext e.symm
  rw [split_normal,e',map_add,hx,zero_add,map_add,hd (Half.subleading_low N),zero_add]

theorem surface_drops (w : ℝ) : Drops (surface u r w) := fun {_} => surface_low u r w

theorem normal_zero (w : ℝ) (N : R) (p : Test u) : surface u r w (normalOp u N p) = 0 := by
  rw [visible u _ (surface_drops u r w),surface_energy]

theorem restricted_HH (p : Test u) :
    (normalOp u N (normalOp u M p) - normalOp u M (normalOp u N p)).val =
      Complex.I • Calculus.D (shiftBy metric.w N M) p.val :=
  LinearMap.congr_fun (Half.half_HH u 0 N M) p.val

theorem structure_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    Calculus.D (shiftBy metric.w N M) p ∈ domain (Admits u) := by
  have h := (normalOp u N (normalOp u M ⟨p,hp⟩) - normalOp u M (normalOp u N ⟨p,hp⟩)).property
  rw [restricted_HH] at h
  have e := (domain _).smul_mem Complex.I⁻¹ h
  rwa [inv_smul_smul₀ Complex.I_ne_zero] at e

def structureOp (N M : R) : Module.End ℂ (Test u) :=
  (Calculus.D (shiftBy metric.w N M)).restrict (p := domain (Admits u)) (structure_mem u N M)

theorem bracket (p : Test u) :
    normalOp u N (normalOp u M p) - normalOp u M (normalOp u N p) =
      Complex.I • structureOp u N M p := Subtype.ext (restricted_HH u N M p)


theorem Normal.structure_zero {u : Interaction} {J : Test u →ₗ[ℂ] E} (h : Normal J)
    (N M : R) (p : Test u) : J (structureOp u N M p) = 0 := by
  have e := congrArg J (bracket u N M p)
  erw [map_sub J,map_smul,h N,h M,sub_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left Complex.I_ne_zero

theorem structure_zero (w : ℝ) (N M : R) (p : Test u) : surface u r w (structureOp u N M p) = 0 :=
  Normal.structure_zero (normal_zero u r w) N M p

def Joint (J : Test u →ₗ[ℂ] E) := Normal J ∧ Spatial u r J

variable {J : Test u →ₗ[ℂ] E}

theorem old_joint (h : Joint u r J) (n : ℕ) : Stationary.Joint u r (J.comp (lift u n)) := by
  have hd := old_spatial u r h.2 n
  refine ⟨(Stationary.balance_iff u (Stationary.spatial_drops u r hd)).mpr ?_,hd⟩
  intro N q
  rw [LinearMap.comp_apply,lift_insert,← visible u N (spatial_drops u r h.2)]
  exact h.1 N _

theorem joint_iff_old : Joint u r J ↔ ∀ n, Stationary.Joint u r (J.comp (lift u n)) := by
  refine ⟨old_joint u r,fun h => ?_⟩
  have hd : Spatial u r J := by
    intro X p
    refine lift_induction u (fun q => J (spatialOp u r X q) = 0) ?_ ?_ ?_ p
    · intro n q
      rw [spatial_lift]
      exact (h n).2 X q
    · intro x y hx hy
      rw [map_add,map_add,hx,hy,zero_add]
    · intro c x hx
      rw [map_smul,map_smul,hx,smul_zero]
  refine ⟨?_,hd⟩
  intro N p
  rw [visible u N (spatial_drops u r hd)]
  refine lift_induction u (fun q => J (Weight.insert (energy u N) q) = 0) ?_ ?_ ?_ p
  · intro n q
    rw [← lift_insert u n (Stationary.energy u N)]
    exact (Stationary.balance_iff u (Stationary.spatial_drops u r (h n).2)).mp (h n).1 N q
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]
  · intro c x hx
    rw [map_smul,map_smul,hx,smul_zero]

#print axioms joint_iff_old
#print axioms visible
#print axioms bracket
#print axioms normal_zero
#print axioms structure_zero
#print axioms old_joint
end ADM.Quantum.GravStationary
