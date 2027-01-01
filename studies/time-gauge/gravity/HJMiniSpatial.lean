import HJMiniControl

/-!
# Spatial constraint on the same normalized chart

The unit-lapse energy need not determine the response to a nonconstant shift.
We keep the full spatial generator before testing specific harmonics.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def liePacked (X : Vec R) : Module.End ℝ (Fields J) :=
  packLinear.comp ((Symbol.shiftLinear chart X).comp unpackLinear)

theorem liePacked_point (X : Vec R) (z : Q) :
    liePacked X z.val = (tangent X).X z := by
  rw [tangent_X]
  rfl

theorem scaleMomentum_spatial (P : ℝ) (z : Q) (X : Vec R) :
    pairing (scaleMomentum P z) ((tangent X).X z) = 0 := by
  have h : pairing (momentumAt z volume) ((tangent X).X z) = 0 :=
    congrFun (congrArg Subtype.val (static_volume X)) z
  rw [scaleMomentum, map_smul, LinearMap.smul_apply, h, smul_zero]

theorem covector_spatial (α : ℝ) {v : Fields J} (hv : UnitTensor v) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ X : Vec R,
      pairing (covector α v u) ((tangent X).X (point α v u)) =
        pairing v ((tangent X).X background) + u * pairing v (liePacked X v) := by
  filter_upwards [raw_near hv] with u hu X
  rw [← liePacked_point, point_field α hv, hu, map_smul (liePacked X),
    covector, map_smul pairing, LinearMap.smul_apply, map_smul, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, map_add (liePacked X),
    map_smul (liePacked X), liePacked_point, map_add, map_smul, smul_eq_mul]

/-- For a transverse mode the entire spatial test is proportional to up.
Its value at linear order is zero for every vector field. -/
theorem spatial_exact (α : ℝ) (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2+d^2 = 1) :
    let v := polarizedMode k b d
    ∀ᶠ u : ℝ in 𝓝 0, ∀ (P p : ℝ) (X : Vec R),
      pairing (momentum α P v u p) ((tangent X).X (point α v u)) =
        u*p / jac v u * pairing v (liePacked X v) := by
  dsimp only
  filter_upwards [covector_spatial α (polarized_unit k b d hk hu)] with u h P p X
  have he := h X
  rw [background, polarizedMode_shift, zero_add] at he
  rw [momentum, map_add, LinearMap.add_apply, scaleMomentum_spatial, zero_add,
    map_smul, LinearMap.smul_apply, shapeMomentum, map_smul, LinearMap.smul_apply,
    horizontal, map_sub, LinearMap.sub_apply, scaleMomentum_spatial, sub_zero, he,
    smul_eq_mul, smul_eq_mul]
  ring

#print axioms liePacked_point
#print axioms scaleMomentum_spatial
#print axioms covector_spatial
#print axioms spatial_exact

end ADM.Quantum.HJ.Mini
