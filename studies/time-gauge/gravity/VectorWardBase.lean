import TensorWardForm
import Mathlib.Analysis.Complex.Basic

/-! # Vanishing tests on selected spatial axes

The one-axis argument permits arbitrary smooth coefficients on the torus.
The exceptional scalar weight zero is dealt with by two available axes,
whose shifts may have arbitrary smooth amplitudes.
-/
noncomputable section
namespace ADM.Quantum.VectorWard
open TorusSpace DensityCov TensorWard
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

def ScalarAxis (i : Fin 3) (B : Form) : Prop :=
  ∀ h f g : R, B (ρ 0 i h f) g + B f (ρ 0 i h g) = 0

namespace ScalarAxis
variable {i j : Fin 3} {B : Form}

theorem pair_test (h : ScalarAxis i B) (f g : R) :
    B f g + (B (sn i) (ρ 0 i (f*cs i) g) - B (cs i) (ρ 0 i (f*sn i) g)) = 0 := by
  have e := congrArg (fun a => B a g) (rho_pair 0 i f)
  simp only [map_sub,LinearMap.sub_apply,sub_zero,one_smul] at e
  linear_combination h (f*cs i) (sn i) g - h (f*sn i) (cs i) g - e

theorem independent (h : ScalarAxis i B) (f g : R) (hg : chart.d i g = 0) :
    B f g = 0 := by
  have hz (a : R) : ρ 0 i a g = 0 := by rw [ρ,hg,mul_zero,zero_smul,zero_add]
  have he := h.pair_test f g
  rwa [hz,hz,map_zero,map_zero,sub_zero,add_zero] at he

theorem zero (hi : ScalarAxis i B) (hj : ScalarAxis j B) (hne : i ≠ j) (f g : R) :
    B f g = 0 := by
  have h : ScalarAxis j B.flip := fun k a b => (add_comm _ _).trans (hj k b a)
  have hs (a : R) : B (sn i) a = 0 :=
    h.independent a (sn i) (by rw [d_sn,if_neg hne.symm])
  have hc (a : R) : B (cs i) a = 0 :=
    h.independent a (cs i) (by rw [d_cs,if_neg hne.symm])
  have he := hi.pair_test f g
  rwa [hs,hc,sub_zero,add_zero] at he
end ScalarAxis

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (T : R → V) (D : (Fin 3 → R) → Module.End ℂ V) (J : V →ₗ[ℂ] E)
  (ha : ∀ f g, T (f+g) = T f + T g)
  (hc : ∀ (r : ℝ) f, T (r • f) = (r : ℂ) • T f)

include ha hc in
private def realKernel : Form :=
  LinearMap.mk₂ ℝ (fun f g => (⟪J (T f),J (T g)⟫_ℂ).re)
    (by intros; simp only [ha,map_add,inner_add_left,Complex.add_re])
    (by intros; simp only [hc,map_smul,inner_smul_left,Complex.conj_ofReal,
      Complex.re_ofReal_mul,smul_eq_mul])
    (by intros; simp only [ha,map_add,inner_add_right,Complex.add_re])
    (by intros; simp only [hc,map_smul,inner_smul_right,Complex.re_ofReal_mul,smul_eq_mul])

include ha hc in
private theorem response (k : Fin 3) (w : ℝ) (h : R)
    (hd : ∀ f g, ⟪J (D (along k h) (T f)),J (T g)⟫_ℂ =
      ⟪J (T f),J (D (along k h) (T g))⟫_ℂ)
    (hr : ∀ f, J (D (along k h) (T f)) = Complex.I • J (T (ρ w k h f))) (f g : R) :
    realKernel T J ha hc (ρ w k h f) g + realKernel T J ha hc f (ρ w k h g) = 0 := by
  have e := hd f g
  rw [hr,hr,inner_smul_left,inner_smul_right,Complex.conj_I,
    neg_mul,neg_eq_iff_add_eq_zero,← mul_add] at e
  exact congrArg Complex.re ((mul_eq_zero.mp e).resolve_left Complex.I_ne_zero)

include ha hc in
private theorem from_kernel (f : R) (h : realKernel T J ha hc f f = 0) : J (T f) = 0 := by
  change RCLike.re ⟪J (T f),J (T f)⟫_ℂ = 0 at h
  rwa [inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at h

include ha hc in
/-- One component, with a possibly different effective weight on each axis.
Only one nonexceptional weight and its axial shifts are needed. -/
theorem component_mod (k : Fin 3) (a : ℝ) (hz : a ≠ 0) (hh : a ≠ 1/2) (ho : a ≠ 1)
    (hd : ∀ h, Axial k h → ∀ f g, ⟪J (D (along k h) (T f)),J (T g)⟫_ℂ =
      ⟪J (T f),J (D (along k h) (T g))⟫_ℂ)
    (hr : ∀ h, Axial k h → ∀ f, J (D (along k h) (T f)) = Complex.I • J (T (ρ a k h f)))
    (f : R) : J (T f) = 0 := by
  have H : AxisWard k a (realKernel T J ha hc) :=
    fun h hx => response T D J ha hc k a h (hd h hx) (hr h hx)
  exact from_kernel T J ha hc f (H.zero hz hh ho f f)

include ha hc in
/-- The two axes may depend on the component under study. -/
theorem transverse_mod (i j : Fin 3) (hne : i ≠ j)
    (hd : ∀ X f g, ⟪J (D X (T f)),J (T g)⟫_ℂ = ⟪J (T f),J (D X (T g))⟫_ℂ)
    (hr : ∀ k, k = i ∨ k = j → ∀ h f,
      J (D (along k h) (T f)) = Complex.I • J (T (ρ 0 k h f))) (f : R) : J (T f) = 0 := by
  have H (k : Fin 3) (hk : k = i ∨ k = j) : ScalarAxis k (realKernel T J ha hc) :=
    fun h => response T D J ha hc k 0 h (hd (along k h)) (hr k hk h)
  exact from_kernel T J ha hc f ((H i (.inl rfl)).zero (H j (.inr rfl)) hne f f)

#print axioms ScalarAxis.zero
#print axioms component_mod
#print axioms transverse_mod
end ADM.Quantum.VectorWard
