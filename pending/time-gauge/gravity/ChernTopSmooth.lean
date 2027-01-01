import ADMInteraction

/-! # The scalar chain rule iterates in the ADM local algebra

A unit scalar variation recovers the specified slope as a local expression.
Commutation of mixed variations gives its field chain rule for arbitrary
variations. Commutation with spatial derivatives gives the spatial rule.
Thus every admitted interaction has an entire sequence of derivatives.
-/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

def Smooth (a : L) : Prop :=
  ∃ U : ℕ → Interaction, (U 0).val = a ∧ ∀ n, (U n).slope = (U (n+1)).val

private def unitScalar : Fields J := pack (0,1)

private theorem one_scalar (z : Q) : region.velocity z scalar unitScalar = 1 := by
  rw [velocity_scalar,unitScalar,project_pack _ (fun _ _ => rfl),unpack_pack]

private theorem first (u : Interaction) (v : Fields J) :
    region.linearChange v u.val =
      u.slope * region.constant (unpack (project region.flip v)).2 := by
  apply region.extForm
  intro z
  rw [Region.read_change,u.field,velocity_scalar,map_mul,Region.read_const]

private theorem first_unit (u : Interaction) : region.linearChange unitScalar u.val = u.slope := by
  apply region.extForm
  intro z
  rw [Region.read_change,u.field,one_scalar,mul_one]

theorem slope_field (u : Interaction) (z : Q) (v : Fields J) :
    region.velocity z u.slope v =
      region.read z (region.linearChange unitScalar u.slope) * region.velocity z scalar v := by
  have h := region.second_symm z v unitScalar u.val
  rw [first_unit,first,Region.velocity_mul,Region.velocity_const,mul_zero,add_zero,
    Region.read_const] at h
  rw [Region.read_change,velocity_scalar,h]

theorem slope_spatial (u : Interaction) (i : I) :
    region.space.d i u.slope =
      region.linearChange unitScalar u.slope * region.space.d i scalar := by
  apply region.extForm
  intro z
  have h := congrArg (fun a => region.velocity z a unitScalar) (u.spatial i)
  simp only [Region.velocity_space,Region.velocity_mul,u.field,one_scalar,mul_one,
    Derivation.map_one_eq_zero,mul_zero,add_zero] at h
  rw [Region.read_space,map_mul,Region.read_change]
  exact h

/-- Scalar derivative as a new, fully certified interaction. -/
def nextInteraction (u : Interaction) : Interaction where
  val := u.slope
  slope := region.linearChange unitScalar u.slope
  spatial := slope_spatial u
  field := slope_field u

theorem smooth_interaction (u : Interaction) : Smooth u.val := by
  refine ⟨fun n => nextInteraction^[n] u,rfl,fun n => ?_⟩
  exact congrArg Interaction.val (Function.iterate_succ_apply' nextInteraction n u).symm

theorem smooth_slope (u : Interaction) : Smooth u.slope := smooth_interaction (nextInteraction u)

theorem smooth_const (r : ℝ) : Smooth (Interaction.const r).val :=
  smooth_interaction _

theorem smooth_field : Smooth scalar := smooth_interaction Interaction.variableField

theorem Smooth.plus {a b : L} (ha : Smooth a) (hb : Smooth b) : Smooth (a+b) := by
  obtain ⟨u,rfl,_⟩ := ha
  obtain ⟨v,rfl,_⟩ := hb
  exact smooth_interaction ((u 0).plus (v 0))

theorem Smooth.product {a b : L} (ha : Smooth a) (hb : Smooth b) : Smooth (a*b) := by
  obtain ⟨u,rfl,_⟩ := ha
  obtain ⟨v,rfl,_⟩ := hb
  exact smooth_interaction ((u 0).product (v 0))

theorem smooth_quartic (m c₄ : ℝ) : Smooth (Interaction.quartic m c₄).val :=
  smooth_interaction _

#print axioms slope_field
#print axioms slope_spatial
#print axioms nextInteraction
#print axioms smooth_interaction
#print axioms smooth_slope
#print axioms smooth_const
#print axioms smooth_field
#print axioms Smooth.plus
#print axioms Smooth.product
#print axioms smooth_quartic
end ADM.Quantum.Chern
