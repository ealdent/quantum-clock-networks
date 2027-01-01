import DeSitterWickRows

/-! # A common dense domain at an arbitrary reference reading -/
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

variable (e : Catalog) (c t : ℝ)

def prepared (w : Balanced e) : fixed e := onFixed e c t (ket e w)

theorem prepared_orthonormal : Orthonormal ℂ (prepared e c t) := by
  classical
  rw [orthonormal_iff_ite]
  intro w z
  rw [prepared,prepared,LinearIsometryEquiv.inner_map_map,orthonormal_iff_ite.mp (orthonormal e)]

def core : Submodule ℂ (↥(fixed e)) := Submodule.span ℂ (Set.range (prepared e c t))

theorem prepared_mem (w : Balanced e) : prepared e c t w ∈ core e c t :=
  Submodule.subset_span ⟨w,rfl⟩

def test (w : Balanced e) : core e c t := ⟨prepared e c t w,prepared_mem e c t w⟩

theorem prepared_total : (core e c t)ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y,rfl⟩ := (onFixed e c t).surjective x
  have h : y ∈ (Submodule.span ℂ (Set.range (ket e)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    refine Submodule.span_induction (p := fun z _ => ⟪z,y⟫_ℂ = 0)
      ?_ (by simp) ?_ ?_ hz
    · rintro _ ⟨w,rfl⟩
      have he := (Submodule.mem_orthogonal _ _).mp hx _ (prepared_mem e c t w)
      rwa [prepared,LinearIsometryEquiv.inner_map_map] at he
    · intro a b _ _ ha hb; rw [inner_add_left,ha,hb,add_zero]
    · intro a b _ hb; rw [inner_smul_left,hb,mul_zero]
  rw [total e,Submodule.mem_bot] at h
  rw [h,map_zero]
  exact Submodule.zero_mem _

def occupation : HilbertBasis (Balanced e) ℂ (↥(fixed e)) :=
  HilbertBasis.mkOfOrthogonalEqBot (prepared_orthonormal e c t) (prepared_total e c t)

theorem occupation_apply (w : Balanced e) : occupation e c t w = prepared e c t w :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (prepared_orthonormal e c t)
    (prepared_total e c t)) w

theorem dense : Dense (core e c t : Set (fixed e)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,core]
  have he : ⇑(occupation e c t) = prepared e c t := funext (occupation_apply e c t)
  rw [← he]
  exact (occupation e c t).dense_span

theorem core_induction {P : core e c t → Prop} (x : core e c t)
    (basis : ∀ w, P (test e c t w)) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v)) (smul : ∀ (r : ℂ) u, P u → P (r • u)) : P x := by
  obtain ⟨v,hv⟩ := x
  exact Submodule.span_induction (p := fun z h => P ⟨z,h⟩)
    (by rintro _ ⟨w,rfl⟩; exact basis w) zero
    (fun a b ha hb => add ⟨a,ha⟩ ⟨b,hb⟩)
    (fun a b hb => smul a ⟨b,hb⟩) hv

def extend (f : Balanced e → fixed e) : ↥(core e c t) →ₗ[ℂ] ↥(fixed e) :=
  (Finsupp.linearCombination ℂ f).comp (prepared_orthonormal e c t).linearIndependent.repr

theorem extend_test (f : Balanced e → fixed e) (w : Balanced e) :
    extend e c t f (test e c t w) = f w := by
  have h := congrArg (Finsupp.linearCombination ℂ f)
    ((prepared_orthonormal e c t).linearIndependent.repr_eq_single w (test e c t w) rfl)
  rw [Finsupp.linearCombination_single,one_smul] at h
  exact h

theorem extend_symmetric (f : Balanced e → fixed e)
    (h : ∀ w z, ⟪f w,prepared e c t z⟫_ℂ = ⟪prepared e c t w,f z⟫_ℂ)
    (u v : core e c t) :
    ⟪extend e c t f u,v.val⟫_ℂ = ⟪u.val,extend e c t f v⟫_ℂ := by
  refine core_induction e c t (P := fun x => ⟪extend e c t f x,v.val⟫_ℂ =
      ⟪x.val,extend e c t f v⟫_ℂ) u ?_ (by simp) ?_ ?_
  · intro w
    rw [extend_test]
    refine core_induction e c t (P := fun x => ⟪f w,x.val⟫_ℂ =
      ⟪prepared e c t w,extend e c t f x⟫_ℂ) v ?_ (by simp) ?_ ?_
    · intro z
      rw [extend_test]
      exact h w z
    · intro x y hx hy; simp only [map_add,Submodule.coe_add,inner_add_right,hx,hy]
    · intro a x hx; simp only [map_smul,Submodule.coe_smul,inner_smul_right,hx]
  · intro x y hx hy; simp only [map_add,Submodule.coe_add,inner_add_left,hx,hy]
  · intro a x hx; simp only [map_smul,Submodule.coe_smul,inner_smul_left,hx]

#print axioms dense
#print axioms core_induction
#print axioms extend_symmetric
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
