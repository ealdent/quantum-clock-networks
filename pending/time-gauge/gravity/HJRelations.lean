import HJSpace
import ADMIntrinsic
import ADMLocalLapse
import HJRecursion

/-! # Integrated gradient identities on the smooth torus -/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

def volume := ofLabel metric.v
def curvature (N : R) := ofLabel (U N)

theorem sym (N : R) (a b : Integrated) : pairAt N a b = pairAt N b a := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  obtain ⟨b,rfl⟩ := ofLabel_surjective b
  rw [pairAt_label, pairAt_label, ofLabel_eq]
  exact fun z => gamma_symm N z a b

theorem pair_zero (a b : Integrated) : pairAt 0 a b = 0 := by
  apply Subtype.ext
  funext z
  have h : ∀ p, (kernel 0).A z p = 0 := by
    intro p
    rw [scale_kernel 0]
    funext j
    exact zero_mul _
  rw [pairAt_eval, normal_A, h, map_zero]
  rfl

theorem curvature_zero : curvature 0 = 0 := by
  simp only [curvature, U, normal, Region.normal_U, potentialDensity, map_zero, zero_mul]

theorem sym3 (N M : R) (a b d : Integrated) :
    pairAt N a (pairAt M b d) + pairAt N b (pairAt M d a) + pairAt N d (pairAt M a b) =
    pairAt M a (pairAt N b d) + pairAt M b (pairAt N d a) + pairAt M d (pairAt N a b) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  obtain ⟨b,rfl⟩ := ofLabel_surjective b
  obtain ⟨d,rfl⟩ := ofLabel_surjective d
  apply Subtype.ext
  funext z
  simp only [pairAt_label, Submodule.coe_add, Pi.add_apply, ofLabel_eval]
  exact cyclic N M z a b d

theorem sym_cross (N M : R) (a : Integrated) (h : ∀ X, shiftAt X a = 0) :
    pairAt N a (curvature M) = pairAt M a (curvature N) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  rw [curvature, curvature, pairAt_label, pairAt_label, ofLabel_eq]
  intro z
  apply gamma_U
  intro X y
  have e := h X
  rw [shiftAt_label] at e
  exact congrFun (congrArg Subtype.val e) y

theorem trace_pair (a : Integrated) :
    pairAt 1 volume a = (-1/4 : ℝ) • scaleAt a := by
  apply Subtype.ext
  funext z
  rw [sym 1 volume a, pairAt_eval, volume, momentumAt_label, normal_A]
  change region.calculus.pair (momentumAt z a) ((kernel 1).A z (region.mom z metric.v)) = _
  rw [volume_dilation, map_smul, smul_eq_mul]
  rfl

theorem scale_pair (N : R) (a b : Integrated) :
    scaleAt (pairAt N a b) = (-3/2:ℝ) • pairAt N a b +
      pairAt N (scaleAt a) b + pairAt N a (scaleAt b) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  obtain ⟨b,rfl⟩ := ofLabel_surjective b
  apply Subtype.ext
  funext z
  simp only [pairAt_label, scaleAt_label, Submodule.coe_add, Pi.add_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, ofLabel_eval]
  exact dilation_gamma z N a b

theorem scale_curvature (N : R) :
    scaleAt (curvature N) = (1/2:ℝ) • curvature N := by
  apply Subtype.ext
  funext z
  rw [curvature, scaleAt_label]
  exact dilation_potential z N

theorem spatial_pair (X : Vec R) (N : R) (a b : Integrated) :
    shiftAt X (pairAt N a b) = -pairAt (chart.dir X N) a b +
      pairAt N (shiftAt X a) b + pairAt N a (shiftAt X b) := by
  obtain ⟨a,rfl⟩ := ofLabel_surjective a
  obtain ⟨b,rfl⟩ := ofLabel_surjective b
  apply Subtype.ext
  funext z
  simp only [pairAt_label, shiftAt_label, Submodule.coe_add, Pi.add_apply,
    Submodule.coe_neg, Pi.neg_apply, ofLabel_eval]
  exact gamma_shift X N z a b

theorem static_volume (X : Vec R) : shiftAt X volume = 0 := by
  rw [volume, ← smeared_one, shiftAt_label]
  apply Subtype.ext
  funext z
  rw [ofLabel_eval, tangent_volume, dir_one, volume_value]
  simp

theorem static_curvature (X : Vec R) : shiftAt X (curvature 1) = 0 := by
  have h : shiftAt X (curvature 1) = -curvature (chart.dir X 1) := by
    apply Subtype.ext
    funext z
    rw [curvature, shiftAt_label]
    exact U_shift X 1 z
  rw [h, dir_one, curvature_zero, neg_zero]

def system : Gradient.System R (Vec R) Integrated where
  g := pairAt
  u := curvature
  v := volume
  E := scaleAt
  D := shiftAt
  symmetry := sym
  cyclic := sym3
  cross := sym_cross
  dilation := trace_pair
  weight_g := scale_pair
  weight_u := scale_curvature
  static_g X a b ha hb := by
    rw [spatial_pair, dir_one, pair_zero, ha, hb, map_zero, map_zero,
      LinearMap.zero_apply, neg_zero, zero_add, zero_add]
  static_u := static_curvature
  static_v := static_volume

#print axioms pair_zero
#print axioms sym3
#print axioms sym_cross
#print axioms trace_pair
#print axioms scale_pair
#print axioms spatial_pair
#print axioms system
end ADM.Quantum.HJ
