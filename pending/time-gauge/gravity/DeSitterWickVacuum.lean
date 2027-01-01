import DeSitterWickClosure

/-! # Agreement with the existing physical vacuum construction -/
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

def vacant : Balanced e := ⟨0,by ext; simp [momentum]⟩

def vacuum : core e c t := test e c t (vacant e)

theorem vacuum_val : (vacuum e c t).val = state e c t := by
  change onFixed e c t (ket e (vacant e)) = onFixed e c t (ground e)
  congr 1
  exact Subtype.ext Occupation.zero

theorem hit_ground (g : Ordered e) :
    hit e c t B g (vacant e) = Burst.term e c t (fun g => B g allUp) g := by
  apply Subtype.ext
  change prepare e c t (monomial e g.val 0 (B g)) = _
  rw [monomial_ground,map_smul,map_sub,Burst.term,Submodule.coe_smul,Submodule.coe_sub,
    Triad.excited_val,Triad.opposite_val]

theorem vacuum_cutoff (s : Finset Site) :
    truncate e c t B s (vacuum e c t) =
      ∑ g ∈ cutoff e s, Burst.term e c t (fun g => B g allUp) g := by
  simp only [truncate,LinearMap.sum_apply,vacuum,local_test,hit_ground]

theorem vacuum_act (h : Decay e B) :
    act e c t B h (vacuum e c t) = Burst.synth e c t (fun g => B g allUp) := by
  have he := action_sum e c t B h (vacuum e c t)
  simp only [vacuum,local_test,hit_ground] at he
  exact he.unique (Burst.hasSum e c t _ h.pure)

theorem vacuum_graph (h : Decay e B) :
    (state e c t,Burst.synth e c t (fun g => B g allUp)) ∈ (operator e c t B h).graph :=
  (operator e c t B h).mem_graph_iff.mpr ⟨vacuum e c t,vacuum_val _ _ _,vacuum_act _ _ _ _ _⟩

theorem vacuum_instant (s : Finset Site) :
    (truncate e c t (fun g => instant c t g.val) s (vacuum e c t)).val =
      EinsteinVertex.Collinear.response e c t 1 s := by
  rw [vacuum_cutoff,EinsteinVertex.Collinear.response_eq]
  unfold EinsteinVertex.Collinear.transition
  simp only [Pi.one_apply,one_mul,allUp,instant_vacuum]

#print axioms vacuum_act
#print axioms vacuum_graph
#print axioms vacuum_instant
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
