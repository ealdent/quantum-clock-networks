import ExpandingFourthRigidity
import ChernNorm

/-! # A genuine infinitesimally spatially invariant ambiguity without fixed weight

The Chern–Simons functional survives the remaining conformal equation.
Its quadratic contribution at higher order is detectable.
-/
noncomputable section
namespace ADM.Quantum.Response.Fourth
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "A₀" => Conformal.curvature
local notation "v₀" => region.calculus.value

local notation "CS" => ADM.Quantum.Chern.label

def alternative (a b : ℝ) : L := (a^3) • density + b • CS

theorem metric_chern : Geometry CS := by
  intro z p
  rw [Chern.value_label,Chern.value_label,show g (fixed z p) = g z from rfl]

theorem chern_conformal (f : L) : ofLabel (Conformal.Z f CS) = 0 := by
  apply Subtype.ext
  funext z
  change avg (region.read z (Conformal.Z f CS)) = 0
  rw [Conformal.avg_Z,Conformal.read_field]
  exact Chern.conformal _ _ _

theorem metric_alternative (a b : ℝ) : Geometry (alternative a b) := by
  intro z p
  rw [alternative,HJ.value_add,HJ.value_add,HJ.value_smul,HJ.value_smul,
    metric_density,metric_chern,HJ.value_smul,HJ.value_smul]

theorem static_alternative (a b : ℝ) : Static (alternative a b) := by
  rw [static_iff]
  intro X
  have e := (static_iff density).mp static_density X
  rw [alternative,map_add,map_smul,map_smul,map_add,map_smul,map_smul,e,
    shiftAt_label,Chern.tangent_zero,smul_zero,smul_zero,zero_add]

theorem solves_alternative {a c : ℝ} (h : a*c = -4) (κ b : ℝ) :
    Solves κ c a (alternative a b) := by
  rw [solves_iff h (metric_alternative a b)]
  intro f
  have e : alternative a b - (a^3) • density = b • CS := by
    unfold alternative
    abel
  rw [e,← Conformal.action_label,map_smul,map_smul,Conformal.action_label,
    chern_conformal,smul_zero]

theorem alternative_injective (a : ℝ) :
    Function.Injective (fun b : ℝ => ofLabel (alternative a b)) := by
  have hn : ofLabel CS ≠ 0 := by
    intro e
    have h := Chern.self_ne_zero
    rw [e,map_zero] at h
    exact h rfl
  intro b d h
  simp only [alternative,map_add,map_smul] at h
  exact smul_left_injective ℝ hn (add_left_cancel h)

def quadratic (a b : ℝ) : Integrated :=
  pairAt 1 (ofLabel (alternative a b)) (ofLabel (alternative a b))

theorem second_difference (a b : ℝ) :
    quadratic a b + quadratic a (-b) - (2:ℝ) • quadratic a 0 =
      (2*b^2) • pairAt 1 (ofLabel CS) (ofLabel CS) := by
  simp only [quadratic,alternative,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  module

theorem quadratic_detectable (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ∃ z : Q, 0 < (quadratic a b + quadratic a (-b) - (2:ℝ) • quadratic a 0).val z := by
  obtain ⟨z,hz⟩ := Chern.self_pos
  refine ⟨z,?_⟩
  rw [second_difference,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hb)) hz

#print axioms metric_alternative
#print axioms static_alternative
#print axioms solves_alternative
#print axioms alternative_injective
#print axioms second_difference
#print axioms quadratic_detectable
end ADM.Quantum.Response.Fourth
