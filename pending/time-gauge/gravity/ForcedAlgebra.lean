import ForcedShift
import WeightGenerators

/-! # What a common test algebra is forced to contain

The choice of seven strictly positive lapses suffices. The only
configuration tests required initially are the unit and total volume. -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight Algebraic
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 215000

def AxisProfile (f : R) := ∃ i : I, f = sn i ∨ f = cs i
def Probe (N : R) := N = 1 ∨ ∃ f, AxisProfile f ∧ N = 1 + 1 + f

theorem probe_forward {N : R} (h : Probe N) : Forward N := by
  rcases h with rfl | ⟨f,⟨i,h⟩,rfl⟩
  · intro x
    rw [map_one]
    exact one_pos
  intro x
  have e := congrArg (eval x) (circle i)
  rcases h with rfl | rfl <;>
    simp only [map_add,map_pow,map_one] at e ⊢ <;>
    nlinarith [sq_nonneg (eval x (sn i)),sq_nonneg (eval x (cs i))]

structure Core (u : Interaction) (Λ : ℝ) (W : Submodule ℂ Wave) : Prop where
  one : seed ∈ W
  volume : atom metric.v ∈ W
  product : ∀ {p q : Wave}, p ∈ W → q ∈ W → waveMul p q ∈ W
  normal : ∀ N, Probe N → ∀ {p : Wave}, p ∈ W → H u Λ N p ∈ W

theorem kinetic_product (N : R) (a b : L) :
    gravK N (mult a (atom b)) = (-2:ℂ) • atom (γ N a b) := by
  have h := gravK_mul_atom N a b
  rwa [br_apply,gravK_atom,map_zero,sub_zero] at h

theorem volume_test (N : R) :
    gravK N (mult metric.v (atom metric.v)) = (3/4:ℂ) • atom (smearedVolume N) := by
  rw [kinetic_product,← mult_seed,γ,mult_volume_pair,LinearMap.smul_apply,
    smul_smul,mult_seed,show (-2:ℂ)*(-3/8) = 3/4 by norm_num]

theorem unscale {W : Submodule ℂ Wave} {c : ℂ} {p : Wave}
    (hc : c ≠ 0) (h : c • p ∈ W) : p ∈ W := by
  have s := W.smul_mem c⁻¹ h
  rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at s

namespace Core
variable {u : Interaction} {Λ : ℝ} {W : Submodule ℂ Wave} {p : Wave} (h : Core u Λ W)
include h

theorem profile {f : R} (hf : AxisProfile f) (hp : p ∈ W) : H u Λ f p ∈ W := by
  have a := h.normal _ (Or.inr ⟨_,hf,rfl⟩) hp
  rw [H_add,H_add,LinearMap.add_apply,LinearMap.add_apply] at a
  have t := h.normal 1 (Or.inl rfl) hp
  exact (W.add_mem_iff_right (W.add_mem t t)).mp a

theorem potential {N : R} (hn : ∀ {q}, q ∈ W → H u Λ N q ∈ W) :
    atom (Quantum.normal u Λ N).U ∈ W := by
  have e := hn h.one
  rwa [H_base,LinearMap.add_apply,gravK_seed,zero_add,mult_seed] at e

theorem kinetic {N : R} (hn : ∀ {q}, q ∈ W → H u Λ N q ∈ W) (hp : p ∈ W) :
    gravK N p ∈ W := by
  have e := W.sub_mem (hn hp) (h.product (h.potential hn) hp)
  rwa [H_base,LinearMap.add_apply,waveMul_atom,add_sub_cancel_right] at e

theorem contraction {a b : L} (ha : atom a ∈ W) (hb : atom b ∈ W) :
    atom (γ 1 a b) ∈ W := by
  have e := h.kinetic (h.normal 1 (Or.inl rfl)) (h.product ha hb)
  rw [waveMul_atom,kinetic_product] at e
  exact unscale (by norm_num : (-2:ℂ) ≠ 0) e

theorem volume_profile {f : R} (hf : AxisProfile f) :
    atom (smearedVolume f) ∈ W := by
  have e := h.kinetic (h.profile hf) (h.product h.volume h.volume)
  rw [waveMul_atom,volume_test] at e
  exact unscale (by norm_num : (3/4:ℂ) ≠ 0) e

theorem shifted {f : R} (hf : AxisProfile f) : shiftedVolume f ∈ W := by
  have v := h.volume_profile hf
  have hn := @h.normal 1 (Or.inl rfl)
  have e := W.sub_mem (hn (h.profile hf v)) (h.profile hf (hn v))
  have d := LinearMap.congr_fun (HH u Λ 1 f) (atom (smearedVolume f))
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,LinearMap.smul_apply] at d
  rw [d] at e
  exact unscale Complex.I_ne_zero e

theorem inverse (i : I) : atom (diagInv i) ∈ W := by
  have e := W.add_mem (h.shifted (f:=sn i) ⟨i,Or.inl rfl⟩)
    (h.shifted (f:=cs i) ⟨i,Or.inr rfl⟩)
  rw [inverse_pair] at e
  exact unscale Complex.I_ne_zero e

end Core

#print axioms probe_forward
#print axioms kinetic_product
#print axioms volume_test
#print axioms Core.profile
#print axioms Core.potential
#print axioms Core.kinetic
#print axioms Core.contraction
#print axioms Core.volume_profile
#print axioms Core.shifted
#print axioms Core.inverse
end ADM.Quantum.Forced
