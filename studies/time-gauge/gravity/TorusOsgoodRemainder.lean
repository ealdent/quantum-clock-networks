import TorusOsgoodMixed

/-! # Exact single-product defect with no smoothness assumption on the localizer -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}

open AntiWick.Infinite (analyze operator_inner operator_norm operator_selfAdjoint AllMode neutral)
variable [DecidableEq κ]


def Probe.product (F G : Probe κ) : Probe κ where
  value z := F.value z * G.value z
  cap := F.cap * G.cap
  measurable := F.measurable.mul G.measurable
  bounded z := by
    rw [abs_mul]
    exact mul_le_mul (F.bounded _) (G.bounded _) (abs_nonneg _)
      ((abs_nonneg _).trans (F.bounded z))

theorem Probe.cross (F G : Probe κ) (x y : Fock κ) :
    ⟪F.env.mult x,G.env.mult y⟫_ℂ = ⟪x,(F.product G).op y⟫_ℂ := by
  rw [Envelope.cross,Probe.op,operator_inner]
  apply integral_congr_ae
  filter_upwards with z
  simp only [env,product,Complex.conj_ofReal,Complex.ofReal_mul]

theorem Probe.analyzed (F : Probe κ) (x y : Fock κ) :
    ⟪analyze κ x,F.env.mult y⟫_ℂ = ⟪x,F.op y⟫_ℂ := by
  rw [L2.inner_def,Probe.op,operator_inner]
  apply integral_congr_ae
  filter_upwards [F.env.mult_ae y] with z hz
  rw [hz,RCLike.inner_apply']
  exact (mul_assoc _ _ _).symm

def Probe.deficiency (F : Probe κ) := (F.product F).op - F.op * F.op

def Probe.residual (F : Probe κ) (x : Fock κ) := F.env.mult x - analyze κ (F.op x)

theorem Probe.residual_product (F G : Probe κ) (x y : Fock κ) :
    ⟪F.residual x,G.env.mult y⟫_ℂ = ⟪x,((F.product G).op - F.op * G.op) y⟫_ℂ := by
  have he : ⟪F.op x,G.op y⟫_ℂ = ⟪x,F.op (G.op y)⟫_ℂ :=
    (operator_selfAdjoint F.value F.measurable F.bounded).isSymmetric _ _
  rw [residual,inner_sub_left,cross,analyzed,he,ContinuousLinearMap.sub_apply,
    inner_sub_right,ContinuousLinearMap.mul_apply]

theorem Probe.residual_orthogonal (F : Probe κ) (x y : Fock κ) :
    ⟪F.residual x,analyze κ y⟫_ℂ = 0 := by
  rw [← inner_conj_symm,residual,inner_sub_right,analyzed,
    LinearIsometry.inner_map_map,sub_self,map_zero]

theorem Probe.residual_sq (F : Probe κ) (x : Fock κ) :
    ‖F.residual x‖^2 = Osgood.expect F.deficiency x := by
  unfold Osgood.expect deficiency
  rw [← F.residual_product]
  have he : ⟪F.residual x,F.residual x⟫_ℂ = ⟪F.residual x,F.env.mult x⟫_ℂ := by
    conv => lhs; rhs; rw [residual]
    rw [inner_sub_right,residual_orthogonal,sub_zero]
  rw [← he]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

#print axioms Probe.residual_sq
#print axioms Probe.residual_product
end ADM.Quantum.Osgood
