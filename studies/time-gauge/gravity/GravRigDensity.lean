import GravRigFlow
import GravRigApprox

/-! # Density after averaging the actual algebraic ADM test packets -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

variable (u : Interaction) (r : Stationary.Critical u) (k : ℝ)

private theorem polynomial_dense (D : Dynamics Weighted) :
    DenseRange (fun p =>
      ((polynomial p).val, D.average (polynomial p))) := by
  let S := Set.range (fun p => ((polynomial p).val, D.average (polynomial p)))
  let F := (fun v => (maskCLM v, averageMask D v))
  have hF : Continuous F := maskCLM.continuous.prodMk (averageMask D).continuous
  have hd : DenseRange (fun p => shift (Real.log 2) (chart (J p))) :=
    (shift (Real.log 2)).surjective.denseRange.comp
      (chart.surjective.denseRange.comp J_dense chart.continuous) (shift _).continuous
  have hmem (v : LogSpace) : F v ∈ closure S := by
    refine hd.induction_on v (p:=fun z => F z ∈ closure S)
      (isClosed_closure.preimage hF) ?_
    intro p
    obtain ⟨q,hq⟩ := smooth_packet p
    exact subset_closure ⟨q,by dsimp only; rw [hq]; rfl⟩
  intro z
  refine D.graph_dense.induction_on z (p:=fun t => t ∈ closure S) isClosed_closure ?_
  intro x
  exact isClosed_closure.mem_of_tendsto ((approx_log x).prodMk_nhds (approx_average D x))
    (Eventually.of_forall fun n => hmem _)

theorem graph_dense : DenseRange (fun p => (packet u r p,eta u r k p)) := by
  rintro ⟨v,y⟩
  let F := fun z : LogSpace × Weighted => (chart.symm z.1,z.2)
  have hc : Continuous F := (chart.symm.continuous.comp continuous_fst).prodMk continuous_snd
  have he : F (chart v,y) = (v,y) := by simp only [F,chart.symm_apply_apply]
  rw [← he]
  refine (polynomial_dense (dynamics k)).induction_on (chart v,y)
    (p:=fun z => F z ∈ closure (Set.range (fun p => (packet u r p,eta u r k p))))
    (isClosed_closure.preimage hc) ?_
  intro p
  apply subset_closure
  refine ⟨GravStationary.canonical u p,?_⟩
  dsimp only [F,eta,test,LinearMap.comp_apply]
  rw [packet_canonical,GravStationary.universal_canonical,polynomial_val,chart.symm_apply_apply]

theorem eta_dense : DenseRange (eta u r k) := by
  intro y
  apply (graph_dense u r k).induction_on ((0:Space),y)
    (p:=fun z => z.2 ∈ closure (Set.range (eta u r k)))
    (isClosed_closure.preimage continuous_snd)
  intro p
  exact subset_closure ⟨p,rfl⟩

theorem no_continuous_extension (F : Space → Weighted) (hc : Continuous F)
    (h : ∀ p, F (packet u r p) = eta u r k p) : False := by
  have hz : ∀ z : Space × Weighted, F z.1 = z.2 := fun z =>
    (graph_dense u r k).induction_on z
      (isClosed_eq (hc.comp continuous_fst) continuous_snd) h
  have hn : ray 0 ≠ 0 := by
    intro e
    have a := ray_norm 0
    rw [e,norm_zero] at a
    exact zero_ne_one a
  exact hn ((hz (0,ray 0)).symm.trans (hz (0,0)))

#print axioms graph_dense
#print axioms eta_dense
#print axioms no_continuous_extension
end ADM.Quantum.GravJoint.Rig
