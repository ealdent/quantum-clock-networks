import TwoNormal
import TwoSpatial

/-! # The full metric-dependent bracket before and after the normal quotient -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (halfH shiftBy)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1130000

variable {u : Interaction} (r : Independent u) (c Λ : ℝ) (N M : R)

theorem restricted_HH (p : Test u) :
    (normalOp r Λ N (normalOp r Λ M p) - normalOp r Λ M (normalOp r Λ N p)).val =
      Complex.I • Calculus.D (shiftBy metric.w N M) p.val :=
  LinearMap.congr_fun (Half.half_HH u Λ N M) p.val

include r in
theorem structure_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    Calculus.D (shiftBy metric.w N M) p ∈ domain (Admits u) := by
  have h := (normalOp r 0 N (normalOp r 0 M ⟨p,hp⟩) -
    normalOp r 0 M (normalOp r 0 N ⟨p,hp⟩)).property
  rw [restricted_HH] at h
  have e := (domain _).smul_mem Complex.I⁻¹ h
  rwa [inv_smul_smul₀ Complex.I_ne_zero] at e

def structureOp (N M : R) : Module.End ℂ (Test u) :=
  (Calculus.D (shiftBy metric.w N M)).restrict (p := domain (Admits u))
    (structure_mem r N M)

theorem bracket (p : Test u) :
    normalOp r Λ N (normalOp r Λ M p) - normalOp r Λ M (normalOp r Λ N p) =
      Complex.I • structureOp r N M p :=
  Subtype.ext (restricted_HH r Λ N M p)

theorem commutes_on_line (p : Test u) :
    surface r c (normalOp r Λ N (normalOp r Λ M p)) =
      surface r c (normalOp r Λ M (normalOp r Λ N p)) := by
  simp only [normal_at,mul_smul_comm,mul_left_comm]

theorem structure_zero (p : Test u) : surface r c (structureOp r N M p) = 0 := by
  have e := congrArg (surface r c) (bracket r 0 N M p)
  erw [map_sub (surface r c),map_smul,commutes_on_line,sub_self] at e
  exact (smul_eq_zero.mp e.symm).resolve_left Complex.I_ne_zero

theorem joint_image (p : Test u) :
    surface r (-(2*Λ)) (normalOp r Λ N p) = 0 ∧
    surface r (-(2*Λ)) (structureOp r N M p) = 0 ∧
    ∀ X, surface r (-(2*Λ)) (spatialOp r X p) =
      HalfFock.D X (surface r (-(2*Λ)) p) :=
  ⟨normal_zero r Λ N p,structure_zero r _ N M p,fun X => spatial_at r _ X p⟩

#print axioms restricted_HH
#print axioms bracket
#print axioms commutes_on_line
#print axioms structure_zero
#print axioms joint_image
end ADM.Quantum.Two
