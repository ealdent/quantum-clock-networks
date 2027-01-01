import DeSitterWickPath
import DeSitterWickParity

/-! # Finite site cutoffs in the common rapid-domain representation -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


open scoped Classical
variable (e : Catalog) (c t : ℝ) (B : Coeffs e) (s : Finset Site)

def mask : Coeffs e := fun g j => if g ∈ cutoff e s then B g j else 0

theorem mask_rapid (h : Rapid e B) : Rapid e (mask e B s) := by
  intro n
  obtain ⟨C,hC,hb⟩ := h n
  refine ⟨C,hC,fun g j M hM hL => ?_⟩
  by_cases hg : g ∈ cutoff e s
  · simpa only [mask,if_pos hg] using hb g j M hM hL
  · rw [mask,if_neg hg,norm_zero,zero_mul]
    positivity

theorem mask_hermitian (h : Hermitian e B) : Hermitian e (mask e B s) := by
  intro g j
  by_cases hg : g ∈ cutoff e s <;> simp [mask,hg,h g j]

theorem mask_entry (w : Balanced e) (l : Channel e) :
    ampEntry e (mask e B s) w l = if l.1 ∈ cutoff e s then ampEntry e B w l else 0 := by
  by_cases hg : l.1 ∈ cutoff e s <;> simp [ampEntry,scalar,mask,hg,oriented]

theorem mask_hit (w : Balanced e) (g : Ordered e) :
    hit e c t (mask e B s) g w = if g ∈ cutoff e s then hit e c t B g w else 0 := by
  rw [hit_expansion]
  by_cases hg : g ∈ cutoff e s
  · simp only [mask_entry,if_pos hg,hit_expansion]
  · simp [mask_entry,hg]

theorem mask_act (h : Rapid e B) (x : core e c t) :
    act e c t (mask e B s) (mask_rapid e B s h).decay x = truncate e c t B s x := by
  let h' := (mask_rapid e B s h).decay
  refine core_induction e c t (P := fun x =>
    act e c t (mask e B s) h' x = truncate e c t B s x) x ?_ ?_ ?_ ?_
  · intro w
    have ht := action_sum e c t (mask e B s) h' (test e c t w)
    simp only [local_test,mask_hit] at ht
    rw [← ht.tsum_eq,truncate,LinearMap.sum_apply]
    simp only [local_test]
    rw [tsum_eq_sum (s := cutoff e s) (fun g hg => if_neg hg)]
    exact Finset.sum_congr rfl (fun g hg => if_pos hg)
  · simp
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro z x hx
    simp only [map_smul,hx]

def finiteAction (h : Rapid e B) : Module.End ℂ (↥(fast e c t)) :=
  action e c t (mask e B s) (mask_rapid e B s h)

theorem finiteAction_core (h : Rapid e B) (hh : Hermitian e B) (x : core e c t) :
    (finiteAction e c t B s h ⟨x.val,core_fast e c t x.property⟩).val =
      truncate e c t B s x := by
  rw [finiteAction,action_core _ _ _ _ _ (mask_hermitian e B s hh),mask_act e c t B s h]

theorem local_core (g : Ordered e) (x : core e c t) :
    localOp e c t B g x ∈ core e c t := by
  refine core_induction e c t (P := fun x => localOp e c t B g x ∈ core e c t) x ?_ ?_ ?_ ?_
  · intro w
    rw [local_test,hit_expansion]
    exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
      Submodule.smul_mem _ _ (prepared_mem _ _ _ _)
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro z x hx
    rw [map_smul]
    exact Submodule.smul_mem _ z hx

def finiteOp : Module.End ℂ (↥(core e c t)) :=
  (truncate e c t B s).codRestrict _ (fun x => by
    rw [truncate,LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun g _ => local_core e c t B g x)

theorem finiteAction_powers (h : Rapid e B) (hh : Hermitian e B) (x : core e c t) (n : ℕ) :
    ((finiteAction e c t B s h ^ n) ⟨x.val,core_fast e c t x.property⟩).val =
      ((finiteOp e c t B s ^ n) x).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' (finiteOp _ _ _ _ _),Module.End.mul_apply,Module.End.mul_apply]
    have he : (finiteAction e c t B s h ^ n) ⟨x.val,core_fast e c t x.property⟩ =
        ⟨((finiteOp e c t B s ^ n) x).val,core_fast e c t ((finiteOp e c t B s ^ n) x).property⟩ :=
      Subtype.ext ih
    rw [he]
    exact finiteAction_core e c t B s h hh _

#print axioms mask_rapid
#print axioms finiteAction_core
#print axioms finiteAction_powers
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
