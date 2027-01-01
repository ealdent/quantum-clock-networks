import TorusCanonicalScheme

/-! # The calibrated instrument algebra. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}
namespace Scheme
variable (S : Scheme)

theorem read_add (P Q : instruments) :
    S.read (P+Q) = S.read P + S.read Q := by
  obtain ⟨A,h,k⟩ := common_region P Q
  apply Subtype.ext
  change (S.read (P+Q)).val = (S.read P).val + (S.read Q).val
  rw [S.read_apply (P+Q) (h.add k),S.read_apply P h,S.read_apply Q k]
  exact observe_add ..

theorem read_mul (P Q : instruments) :
    S.read (P*Q) = S.read P * S.read Q := by
  obtain ⟨A,h,k⟩ := common_region P Q
  apply Subtype.ext
  change (S.read (P*Q)).val = (S.read P).val * (S.read Q).val
  rw [S.read_apply (P*Q) (h.mul k),S.read_apply P h,S.read_apply Q k]
  exact observe_mul ..

theorem read_star (P : instruments) :
    S.read (star P) = star (S.read P) := by
  apply Subtype.ext
  change (S.read (star P)).val = star (S.read P).val
  rw [S.read_apply (star P) (region_ok P).2,S.read_apply P (region_ok P).1]
  exact observe_star ..

theorem read_smul (z : ℂ) (P : instruments) :
    S.read (z • P) = z • S.read P := by
  apply Subtype.ext
  change (S.read (z • P)).val = z • (S.read P).val
  rw [S.read_apply (z • P) ((region_ok P).1.scale z),
    S.read_apply P (region_ok P).1]
  exact observe_smul ..


def action : instruments ≃⋆ₐ[ℂ] instruments where
  toFun := S.read
  invFun := S.put
  left_inv := S.put_read
  right_inv := S.read_put
  map_add' := S.read_add
  map_mul' := S.read_mul
  map_star' := S.read_star
  map_smul' := S.read_smul

theorem action_apply (P : instruments) {A : Finset Site} (hp : Supported A P.val) :
    (S.action P).val = observe (S.restrict A) P.val := S.read_apply P hp

theorem symm_apply (P : instruments) {A : Finset Site} (hp : Supported A P.val) :
    (S.action.symm P).val = observe (S.restrict A).symm P.val := S.put_apply P hp

theorem action_norm (P : instruments) : ‖S.action P‖ = ‖P‖ :=
  observe_norm (S.restrict (region P)) P.val

theorem action_iso : Isometry S.action := by
  refine Isometry.of_dist_eq (f:=fun P : instruments => S.action P) fun P Q => ?_
  rw [instruments_dist,instruments_dist,←map_sub,S.action_norm]
#print axioms read_add
#print axioms read_mul
#print axioms read_star
#print axioms read_smul
#print axioms action_apply
#print axioms symm_apply
#print axioms action_norm
#print axioms action_iso

end Scheme

end ADM.Quantum.Osgood.Quadratic.Canonical
