import SliceContinuousActsBase
import SliceConeClassification

/-! # Finite positive meters and the common one-site test patch -/
noncomputable section
namespace ADM.Slice.ContinuousMeter
open Pair Filter Sample
open Sample.Binary (site)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
variable {Ω ι E : Type} [TopologicalSpace Ω] [CompactSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Ω → Frame} {A : Surface} {l : Cov} {P : ι → Op E} {D : Readout Ω E}

namespace Realization

theorem reg (l : Cov) : Regular site ℝ l :=
  fun _ _ => Eventually.of_forall fun _ => l.contDiff.contDiffAt

theorem good {f : Frame} (ha : Regular site V A) (hz : jet A 0 ∈ f.dom) :
    Good f site A := by
  intro x hx
  obtain rfl : x = 0 := Finset.mem_singleton.mp hx
  have he := ha 0 (Finset.mem_singleton_self _)
  exact he.and ((Deformation.dJet he.self_of_nhds).continuousAt.eventually
    (f.isOpen.eventually_mem hz))

omit [CompactSpace Ω] [TopologicalSpace Ω] in
theorem common_good (ha : Admissible F A) (σ : ι → Ω) (i₀ : ι) :
    Good (Multi.chart (F ∘ σ) i₀) site A :=
  good ha.1 (fun i => ha.2 (σ i))

omit [CompleteSpace E] in
theorem mark_mem (f : Frame) (a : V) (μ : V →L[ℝ] ℝ) (v : E) :
    mark a μ v ∈ domain f site E := by
  have hm := (Binary.probe f (fun _ => a) (x:=0) (S:=site)
    (Finset.mem_singleton_self _) μ v).property
  have he : mark a μ v = (Binary.probe f (fun _ => a) (x:=0) (S:=site)
      (Finset.mem_singleton_self _) μ v).val := by
    funext B
    simp only [mark,map_sub,Binary.probe,reading]
  rw [he]
  exact hm

def average (σ : ι → Ω) (P : ι → Op E) : C(Ω,ℝ) →L[ℝ] Op E :=
  ∑ i, (ContinuousMap.evalCLM ℝ (σ i)).smulRight (P i)

omit [CompleteSpace E] [CompactSpace Ω] in
theorem average_apply (σ : ι → Ω) (P : ι → Op E) (u : C(Ω,ℝ)) :
    average σ P u = Cone.weighted Finset.univ P (fun i => u (σ i)) := by
  simp only [average,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousMap.evalCLM_apply,Cone.weighted,Complex.coe_smul]

def finite (σ : ι → Ω) (P : ι → Op E) (hs : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i v, 0 ≤ (⟪v,P i v⟫_ℂ).re) (ht : ∑ i, P i = 1) : Readout Ω E where
  avg := average σ P
  one := by simpa only [average_apply,Cone.weighted,ContinuousMap.one_apply,Complex.ofReal_one,
    one_smul] using ht
  self u := by rw [average_apply]; exact Cone.weighted_self hs _ _
  pos u hu v := by
    rw [average_apply,Cone.weighted_form]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hu _) (hp i v)

#print axioms common_good
#print axioms mark_mem
#print axioms finite
end Realization
end ADM.Slice.ContinuousMeter
