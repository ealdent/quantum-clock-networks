import DeSitterWickCore

/-! # Finite cutoffs and their common densely defined symmetric limit -/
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

variable (e : Catalog) (c t : ℝ) (B : Coeffs e)

def hit (g : Ordered e) (w : Balanced e) : fixed e :=
  onFixed e c t ⟨monomial e g.val w.val (B g),monomial_fixed e g.val w.val w.property _⟩

def localOp (g : Ordered e) := extend e c t (hit e c t B g)

theorem local_test (g : Ordered e) (w : Balanced e) :
    localOp e c t B g (test e c t w) = hit e c t B g w :=
  extend_test e c t _ _

def truncate (s : Finset Site) : ↥(core e c t) →ₗ[ℂ] ↥(fixed e) :=
  ∑ g ∈ cutoff e s, localOp e c t B g

theorem truncate_test (w : Balanced e) (s : Finset Site) :
    truncate e c t B s (test e c t w) =
      onFixed e c t ⟨finiteRow e B w.val s,finiteRow_fixed e B w.val w.property s⟩ := by
  simp only [truncate,LinearMap.sum_apply,local_test,hit,← map_sum]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_sum]
  rfl

theorem local_symmetric (g : Ordered e) (hh : ∀ j, B g (flip j) = -conj (B g j))
    (x y : core e c t) :
    ⟪localOp e c t B g x,y.val⟫_ℂ = ⟪x.val,localOp e c t B g y⟫_ℂ := by
  refine extend_symmetric e c t _ ?_ x y
  intro w z
  rw [hit,hit,prepared,prepared,LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map]
  exact monomial_symmetric _ _ _ _ _ hh

theorem truncate_symmetric (hh : Hermitian e B) (s : Finset Site) (x y : core e c t) :
    ⟪truncate e c t B s x,y.val⟫_ℂ = ⟪x.val,truncate e c t B s y⟫_ℂ := by
  simp only [truncate,LinearMap.sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun g _ => local_symmetric e c t B g (hh g) x y

variable (h : Decay e B)

def output (w : Balanced e) : fixed e :=
  onFixed e c t ⟨row e B w.val,row_fixed e B w.val h w.property⟩

def act := extend e c t (output e c t B h)

theorem act_test (w : Balanced e) :
    act e c t B h (test e c t w) = output e c t B h w :=
  extend_test e c t _ _

theorem act_symmetric (hh : Hermitian e B) (x y : core e c t) :
    ⟪act e c t B h x,y.val⟫_ℂ = ⟪x.val,act e c t B h y⟫_ℂ := by
  refine extend_symmetric e c t _ ?_ x y
  intro w z
  rw [output,output,prepared,prepared,LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map]
  exact row_symmetric _ _ _ h hh _

theorem action_sum (x : core e c t) :
    HasSum (fun g => localOp e c t B g x) (act e c t B h x) := by
  refine core_induction e c t (P := fun x => HasSum (fun g => localOp e c t B g x)
    (act e c t B h x)) x ?_ ?_ ?_ ?_
  · intro w
    rw [act_test,output]
    change Tendsto (fun s : Finset (Ordered e) => ∑ g ∈ s, localOp e c t B g (test e c t w))
      atTop (𝓝 _)
    simp only [local_test,hit,← map_sum]
    apply (onFixed e c t).continuous.continuousAt.tendsto.comp
    rw [tendsto_subtype_rng]
    simp only [Submodule.coe_sum]
    exact row_sum e B w.val h
  · simp only [map_zero]
    exact hasSum_zero
  · intro u v hu hv
    simp only [map_add]
    exact hu.add hv
  · intro a u hu
    simp only [map_smul]
    exact hu.const_smul a

theorem truncate_limit (x : core e c t) :
    Tendsto (fun s => truncate e c t B s x) atTop (𝓝 (act e c t B h x)) := by
  simp only [truncate,LinearMap.sum_apply]
  exact (action_sum e c t B h x).comp (cutoff_tendsto e)

def operator : LinearPMap ℂ (↥(fixed e)) (↥(fixed e)) := ⟨core e c t,act e c t B h⟩

theorem operator_dense : Dense ((operator e c t B h).domain : Set (fixed e)) := dense _ _ _

theorem operator_test (w : Balanced e) :
    (prepared e c t w,output e c t B h w) ∈ (operator e c t B h).graph :=
  ((operator e c t B h).mem_graph_iff).mpr ⟨test e c t w,rfl,act_test e c t B h w⟩

#print axioms truncate_symmetric
#print axioms act_symmetric
#print axioms action_sum
#print axioms truncate_limit
#print axioms operator_dense
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
