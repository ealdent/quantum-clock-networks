import SliceFrame
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Spacelike jets, the induced metric and its smooth inverse -/
noncomputable section
namespace ADM.Slice.Lorentz
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Positive definiteness only on the three spatial tangent directions. -/
def Spacelike (g : Metric) (z : Jet) : Prop :=
  ∀ x : X, x ≠ 0 → 0 < g z.1 (z.2 x) (z.2 x)

/-- The induced spatial bilinear form, packed as the map to covectors. -/
def induced (g : Metric) (z : Jet) : X →L[ℝ] Cov :=
  ((ContinuousLinearMap.compL ℝ X V ℝ).flip z.2).comp ((g z.1).comp z.2)

theorem induced_apply (g : Metric) (z : Jet) (x y : X) :
    induced g z x y = g z.1 (z.2 x) (z.2 y) := rfl

def up (g : Metric) (z : Jet) : Cov →L[ℝ] X := (induced g z).inverse

variable {g : Metric} {z : Jet}

theorem induced_smooth (hg : ContDiffAt ℝ ∞ g z.1) : ContDiffAt ℝ ∞ (induced g) z := by
  have hf : ContDiffAt ℝ ∞ (fun z : Jet => g z.1) z :=
    hg.comp z contDiffAt_fst
  exact (((ContinuousLinearMap.compL ℝ X V ℝ).flip.contDiff.contDiffAt).comp
    z contDiffAt_snd).clm_comp (hf.clm_comp contDiffAt_snd)

theorem spacelike_injective (hq : Spacelike g z) : Function.Injective z.2 := by
  apply (injective_iff_map_eq_zero z.2).mpr
  intro x hx
  by_contra hn
  have hr := hq x hn
  simp [hx] at hr

theorem invertible (hq : Spacelike g z) : (induced g z).IsInvertible := by
  let A := (induced g z).toLinearMap
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro x hx
    by_contra hn
    have he : 0 < A x x := hq x hn
    simp [hx] at he
  have hd : Module.finrank ℝ X = Module.finrank ℝ Cov := by
    let E : (X →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Cov := LinearMap.toContinuousLinearMap
    rw [← E.finrank_eq, Module.finrank_linearMap_self]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) hd).mp hi
  exact ⟨(LinearEquiv.ofBijective A ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem up_smooth (hg : ContDiffAt ℝ ∞ g z.1) (hq : Spacelike g z) :
    ContDiffAt ℝ ∞ (up g) z :=
  (invertible hq).contDiffAt_map_inverse.comp z (induced_smooth hg)

theorem up_eq (hq : Spacelike g z) (l : Cov) (x : X) :
    up g z l = x ↔ ∀ y, l y = g z.1 (z.2 x) (z.2 y) := by
  rw [up,(invertible hq).inverse_apply_eq]
  exact ⟨fun he y => DFunLike.congr_fun he y,fun h => ContinuousLinearMap.ext h⟩

theorem up_apply (hq : Spacelike g z) (l : Cov) (x : X) :
    g z.1 (z.2 (up g z l)) (z.2 x) = l x :=
  ((up_eq hq l _).mp rfl x).symm

/-- A single neighbourhood works for all directions, by compactness of the
unit sphere. No uniform coercivity constant is required as an input. -/
theorem spacelike_near (hg : ContDiffAt ℝ ∞ g z.1) (hq : Spacelike g z) :
    ∀ᶠ y in 𝓝 z, Spacelike g y := by
  have hc : ∀ᶠ y in 𝓝 z, ∀ x ∈ _root_.Metric.sphere (0:X) 1, 0 < induced g y x x := by
    apply (isCompact_sphere (0:X) 1).eventually_forall_of_forall_eventually
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      simp [he] at hx
    have hu : ContinuousAt (induced g) z := (induced_smooth (g := g) (z := z) hg).continuousAt
    have hf : ContinuousAt (fun p : Jet × X => induced g p.1) (z,x) := by
      change ContinuousAt (induced g ∘ Prod.fst) (z,x)
      exact ContinuousAt.comp (f := Prod.fst) (g := induced g) hu continuousAt_fst
    have hs : ContinuousAt (fun p : Jet × X => induced g p.1 p.2 p.2) (z,x) :=
      (hf.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    exact hs.eventually (lt_mem_nhds (hq x hn))
  filter_upwards [hc] with y hy
  intro x hx
  have hn := norm_pos_iff.mpr hx
  have hm : ‖x‖⁻¹ • x ∈ _root_.Metric.sphere (0:X) 1 := by
    rw [_root_.Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have h := hy _ hm
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)

#print axioms invertible
#print axioms spacelike_near
#print axioms up_smooth

end ADM.Slice.Lorentz
