import GravStationarySurface

/-!
# Spatial invariance of the integrated gravitational generator

The unsmeared label commutes with every spatial transport. Therefore
the spatial null theorem applies separately to each coefficient, with
no need to adjoin arbitrary local smearings of the connection density.
-/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open Stationary (Critical)
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1200000

variable (u : Interaction) (r : Critical u) (X : Vec R)

theorem d_theta_zero : D X (atom Chern.label) = 0 := by
  rw [D_atom]
  have he : atom ((tangent X).S Chern.label) = 0 := by
    apply Subtype.ext
    funext z
    rw [atom_apply,← ofLabel_eval,Chern.tangent_zero]
    exact Complex.ofReal_zero
  rw [he,smul_zero]

theorem d_theta (p : Test u) : D X (theta u p).val = mult Chern.label (D X p.val) := by
  rw [theta,insert_val,Half.shift_step,d_theta_zero]
  have h : waveMul 0 p.val = 0 := by
    apply Subtype.ext
    funext z
    rw [waveMul_apply]
    exact zero_mul _
  rw [h,zero_add]

theorem d_lift (n : ℕ) (p : Stationary.Test u) :
    D X (lift u n p).val = (lift u n (Stationary.spatialOp u r X p)).val := by
  induction n with
  | zero => rw [lift_zero,lift_zero]; rfl
  | succ n ih => rw [lift_succ,lift_succ,d_theta,ih]; rfl

include r in
theorem spatial_mem (p : Wave) (hp : p ∈ domain (Admits u)) : D X p ∈ domain (Admits u) := by
  refine lift_induction u (fun q => D X q.val ∈ domain (Admits u)) ?_ ?_ ?_ ⟨p,hp⟩
  · intro n q
    rw [d_lift u r]
    exact Subtype.property _
  · intro x y hx hy
    rw [Submodule.coe_add,map_add]
    exact (domain _).add_mem hx hy
  · intro c x hx
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact (domain _).smul_mem _ hx

def spatialOp (X : Vec R) : Module.End ℂ (Test u) :=
  (D X).restrict (p := domain (Admits u)) (spatial_mem u r X)

theorem spatial_lift (n : ℕ) (p : Stationary.Test u) :
    spatialOp u r X (lift u n p) = lift u n (Stationary.spatialOp u r X p) :=
  Subtype.ext (d_lift u r X n p)

theorem spatial_theta (p : Test u) :
    spatialOp u r X (theta u p) = theta u (spatialOp u r X p) := Subtype.ext (d_theta u X p)

theorem spatial_at (w : ℝ) (p : Test u) :
    surface u r w (spatialOp u r X p) = HalfFock.D X (surface u r w p) := by
  refine lift_induction u (fun q =>
    surface u r w (spatialOp u r X q) = HalfFock.D X (surface u r w q)) ?_ ?_ ?_ p
  · intro n q
    rw [spatial_lift,surface_lift,surface_lift,Stationary.spatial_at,map_smul]
  · intro x y hx hy
    rw [map_add,map_add,map_add,map_add,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,map_smul,map_smul,hx]

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

def Spatial (J : Test u →ₗ[ℂ] E) := ∀ X p, J (spatialOp u r X p) = 0

abbrev Drops {u : Interaction} (J : Test u →ₗ[ℂ] E) := Stationary.Lowering.Drops (lowering u) J

variable {J : Test u →ₗ[ℂ] E}

theorem old_spatial (h : Spatial u r J) (n : ℕ) : Stationary.Spatial u r (J.comp (lift u n)) := by
  intro X p
  rw [LinearMap.comp_apply,← spatial_lift,h X]

theorem spatial_drops (h : Spatial u r J) : Drops J := by
  intro a ha p
  refine lift_induction u (fun q => J (Weight.insert (low u ha) q) = 0) ?_ ?_ ?_ p
  · intro n q
    rw [← lift_insert u n (Stationary.low u ha)]
    exact Stationary.spatial_drops u r (old_spatial u r h n) ha q
  · intro x y hx hy
    rw [map_add,map_add,hx,hy,zero_add]
  · intro c x hx
    rw [map_smul,map_smul,hx,smul_zero]

#print axioms d_theta_zero
#print axioms spatial_lift
#print axioms spatial_at
#print axioms spatial_drops
end ADM.Quantum.GravStationary
