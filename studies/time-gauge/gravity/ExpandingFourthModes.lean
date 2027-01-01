import ExpandingFourth
import HJTensor

/-! # Fourth-order tensor symbol and nontriviality of the curvature correction -/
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

theorem pure_momentum {z : Q} (hz : phi z = 0) :
    region.mom z (U 1) = -region.mom z A₀ := by
  rw [curvature_momentum]
  have hp : -pack (einstein (g z)) = pack (-(einstein (g z))) :=
    (map_neg packLinear _).symm
  rw [hp]
  apply mom_of_symmetric
  · intro i j
    exact congrArg Neg.neg (einstein_sym (g z) i j)
  intro u hu
  change avg (region.velocity z (potentialDensity (.const 0) 0 1) (pack u)) = _
  rw [region.euler,derivative_potential,project_pack u hu,unpack_pack]
  let p := (Interaction.const 0).state z
  have e := einstein_potential (g z) p integral u hz
    (by simp only [p,Interaction.state,Interaction.const,constR,map_zero])
    (by simp only [p,Interaction.state,Interaction.const,map_zero])
  rw [e,← pairing_pack,← pairing_pack,← hp,map_neg,LinearMap.neg_apply]

theorem stationary_A : momentumAt (flat 0) (ofLabel A₀) = 0 := by
  have h := pure_momentum (z:=flat 0) rfl
  rw [U_mom_flat] at h
  rw [momentumAt_label]
  exact neg_eq_zero.mp h.symm

theorem polarized_curvature (k : ℕ) (a b : ℝ) :
    hessianAt (flat 0) (ofLabel A₀) (polarizedMode k a b) =
      (-((k:ℝ)^2/2)) • polarizedMode k a b := by
  have h : region.hess (flat 0) A₀ (polarizedMode k a b) =
      -region.hess (flat 0) (U 1) (polarizedMode k a b) := by
    apply sub_eq_zero.mp
    apply pairing_separates
    intro w
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero,map_neg,LinearMap.neg_apply]
    apply (region.second_var (flat 0) A₀ (polarizedMode k a b) w).unique
    apply (region.second_var (flat 0) (U 1) (polarizedMode k a b) w).neg.congr_of_eventuallyEq
    filter_upwards [move_line (flat 0) (polarization k a b,0) (polarization_sym k a b)] with t ht
    have hz : phi (region.move (flat 0) (polarizedMode k a b) t) = 0 := by
      change (region.move (flat 0) (pack (polarization k a b,0)) t).val none = 0
      rw [ht,Pi.add_apply,Pi.smul_apply]
      change (0:R) + t • (0:R) = 0
      rw [smul_zero,zero_add]
    rw [Pi.neg_apply,pure_momentum hz,map_neg,LinearMap.neg_apply,neg_neg]
  rw [hessianAt_label]
  change region.hess (flat 0) A₀ _ = _
  rw [h,U_hess_polarized,neg_smul ((k:ℝ)^2/2) (polarizedMode k a b)]

theorem polarized_density (k : ℕ) (a b : ℝ) :
    hessianAt (flat 0) (ofLabel density) (polarizedMode k a b) =
      ((k:ℝ)^4/2) • polarizedMode k a b := by
  rw [density,← pairAt_label,hessianAt_pair _ _ _ _ stationary_A stationary_A]
  simp only [polarized_curvature,map_smul,kernel_polarizedMode,smul_smul,← add_smul]
  congr 1
  ring

theorem density_nonzero : ofLabel density ≠ 0 := by
  intro e
  have h := polarized_density 1 1 0
  rw [e,map_zero,LinearMap.zero_apply] at h
  exact smul_ne_zero (by norm_num : ((1:ℕ):ℝ)^4/2 ≠ 0)
    (polarizedMode_ne_zero (by decide : 0 < 1) (Or.inl one_ne_zero)) h.symm

#print axioms pure_momentum
#print axioms stationary_A
#print axioms polarized_curvature
#print axioms polarized_density
#print axioms density_nonzero
end ADM.Quantum.Response.Fourth
