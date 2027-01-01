import TorusQuadraticClosureExtend
import TorusQuadraticDynamics

/-! # Operator-norm dynamics of the completed physical wave algebra -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set Topology
open scoped InnerProductSpace ComplexConjugate
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 450000

attribute [local instance] end_star_continuous
local instance : IsTopologicalSemiring End := Closure.topological End

variable {a s c : ℝ} {u : Atlas s c}
variable (w : Window u a) (p q r : Reading a)

theorem instruments_dist (P Q : instruments) : dist P Q = ‖P-Q‖ :=
  dist_eq_norm_sub P.val Q.val

theorem completed_dist (P Q : completed) : dist P Q = ‖P.val-Q.val‖ :=
  dist_eq_norm_sub P.val Q.val

theorem completed_dist_zero (P : completed) : dist P 0 = ‖P‖ :=
  dist_zero_right P.val

theorem dynamics_isometry : Isometry (dynamics w p q) := by
  refine Isometry.of_dist_eq (f:=fun P : instruments => dynamics w p q P) fun P Q => ?_
  rw [instruments_dist,instruments_dist,← map_sub,dynamics_norm]

/-- The unique operator-norm continuous extension of the finite-mode action. -/
def closedDynamics : completed ≃⋆ₐ[ℂ] completed :=
  Closure.extend (S:=instruments) (dynamics w p q) (dynamics_isometry w p q)

@[simp] theorem closedDynamics_include (Q : instruments) :
    closedDynamics w p q (includeOp Q) = includeOp (dynamics w p q Q) :=
  Closure.extend_inc (S:=instruments) _ (dynamics_isometry w p q) Q

theorem closedDynamics_isometry : Isometry (closedDynamics w p q) :=
  Closure.extend_isometry (S:=instruments) _ (dynamics_isometry w p q)

theorem closedDynamics_norm (P : completed) : ‖closedDynamics w p q P‖ = ‖P‖ := by
  have hd := (closedDynamics_isometry w p q).dist_eq P 0
  exact (completed_dist_zero _).symm.trans
    ((congrArg (dist (closedDynamics w p q P)) (map_zero (closedDynamics w p q))).symm.trans
      (hd.trans (completed_dist_zero P)))

theorem closedDynamics_sub (P Q : completed) :
    ‖(closedDynamics w p q P).val-(closedDynamics w p q Q).val‖ = ‖P.val-Q.val‖ :=
  (completed_dist _ _).symm.trans
    (((closedDynamics_isometry w p q).dist_eq P Q).trans (completed_dist _ _))

theorem closedDynamics_sub_include (P : completed) (Q : instruments) :
    ‖(closedDynamics w p q P).val-(dynamics w p q Q).val‖ = ‖P.val-Q.val‖ := by
  have h := closedDynamics_sub w p q P (includeOp Q)
  rw [closedDynamics_include,includeOp_val,includeOp_val] at h
  exact h

theorem closedDynamics_unique {f : completed → completed} (hf : Continuous f)
    (h : ∀ Q, f (includeOp Q) = includeOp (dynamics w p q Q)) (P : completed) :
    f P = closedDynamics w p q P :=
  Closure.unique (S:=instruments) _ (dynamics_isometry w p q) hf h P

theorem closedDynamics_comp (P : completed) :
    closedDynamics w p q (closedDynamics w q r P) = closedDynamics w p r P :=
  Closure.comp (S:=instruments) _ _ _ (dynamics_isometry w p q) (dynamics_isometry w q r)
    (dynamics_isometry w p r) (dynamics_comp w p q r) P

@[simp] theorem closedDynamics_self (P : completed) : closedDynamics w p p P = P :=
  (closedDynamics_unique w p p (f:=id) continuous_id
    (fun Q => by rw [dynamics_self]; rfl) P).symm

theorem closedDynamics_reverse : (closedDynamics w p q).symm = closedDynamics w q p := by
  refine DFunLike.ext _ _ fun P => (closedDynamics w p q).injective ?_
  exact ((closedDynamics w p q).apply_symm_apply P).trans
    ((closedDynamics_comp w p q p P).trans (closedDynamics_self w p P)).symm

#print axioms closedDynamics_include
#print axioms closedDynamics_isometry
#print axioms closedDynamics_norm
#print axioms closedDynamics_sub_include
#print axioms closedDynamics_comp
#print axioms closedDynamics_self
#print axioms closedDynamics_reverse
end ADM.Quantum.Osgood.Quadratic
