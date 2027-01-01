import GowdySpectrumBalance

/-!
# Complete energy eigenbasis after imposing the residual constraint

The unbounded diagonal energies are legitimate on each finite-occupation
string. We first prove graph membership against every coherent test and
then use the exact graph equivalence.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open Occupation

def excess (A : Prescription) (w : Pattern) : ℝ :=
  ∑ i ∈ w.support, 2 * frequency (A.F i) * Circular.count (w i)

def eigenvalue (A : Prescription) (w : Balanced) : ℝ :=
  (bottom A + excess A w.val) / Back.period

@[simp] theorem empty_value (A : Prescription) : eigenvalue A empty = edge A := by
  simp [eigenvalue,empty,excess,edge]

namespace Strict
variable {A : Prescription} (h : Strict A)

include h in
theorem energy_sum (z : Pattern) :
    HasSum (fun i => Circular.energy (A.F i) (A.c i) (z i)) (bottom A + excess A z) := by
  have hb : HasSum (offset A) (bottom A) := h.toForward.offset_summable.hasSum
  have he : HasSum (fun i => 2 * frequency (A.F i) * Circular.count (z i)) (excess A z) := by
    refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi]
    simp [Circular.count]
  exact hb.add he

theorem occupation_term (w : Modes) (z : Pattern) (i : ℕ) :
    ⟪h.normal.term w i,vector z⟫_ℂ = (Circular.energy (A.F i) (A.c i) (z i):ℂ) *
      ⟪gen w,vector z⟫_ℂ := by
  have he := inner_fill (pack w) (word z) i
    (siteEnergy (diagonal (A.F i)) (A.c i) (w.val i)) ((word z).val i)
  have hv := inner_fill (pack w) (word z) i ((pack w).val i) ((word z).val i)
  rw [fill_self] at he
  rw [fill_self,fill_self] at hv
  rw [Prescription.term,localAct,slot_apply,vector,gen]
  change ⟪ket (fill (pack w) i (siteEnergy (diagonal (A.F i)) (A.c i) (w.val i))),ket (word z)⟫_ℂ = _
  rw [he,hv]
  change _ * ⟪siteEnergy (diagonal (A.F i)) _ _,Circular.state (z i)⟫_ℂ =
    _ * (_ * ⟪coherent (w.val i),Circular.state (z i)⟫_ℂ)
  rw [Circular.state_energy,mul_left_comm]

theorem occupation_graph (z : Pattern) :
    (vector z,((bottom A + excess A z : ℝ):ℂ) • vector z) ∈ h.normal.graph := by
  rw [full_graph_iff]
  intro w
  rw [inner_smul_right]
  have he := ((h.energy_sum z).mapL Complex.ofRealCLM).tendsto_sum_nat.mul_const
    ⟪gen w,vector z⟫_ℂ
  have ht := (h.normal.act_limit w).inner (𝕜 := ℂ) (tendsto_const_nhds (x := vector z))
  refine tendsto_nhds_unique he (ht.congr' ?_)
  filter_upwards with n
  simp only [sum_inner,h.occupation_term,Finset.sum_mul,Complex.ofRealCLM_apply]

theorem balanced_graph (z : Balanced) :
    (ket0 z,(eigenvalue A z:ℂ) • ket0 z) ∈ h.normal.metricMean.graph := by
  rw [h.normal.metric_graph,h.normal.physical_graph,h.normal.mem_physicalGraph]
  have ep : period * (eigenvalue A z:ℂ) = ((bottom A + excess A z.val : ℝ):ℂ) := by
    rw [eigenvalue,Complex.ofReal_div,←period_eq,mul_div_cancel₀ _ period_ne]
  change (vector z.val,period • ((eigenvalue A z:ℂ) • vector z.val)) ∈ h.normal.graph
  rw [smul_smul,ep]
  exact h.occupation_graph z.val

def eigenbasis : HilbertBasis Balanced ℂ (↥fixed) :=
  ⟨h.physicalBasis.symm.trans fixedBasis.repr⟩

theorem eigenbasis_apply (w : Balanced) : h.eigenbasis w = h.physicalBasis (ket0 w) := by
  rw [←fixedBasis_apply]
  rfl

theorem empty_ground : h.eigenbasis empty = h.ground := by
  rw [eigenbasis_apply,empty_ket]
  rfl

theorem eigen_graph (z : Balanced) :
    (h.eigenbasis z,(eigenvalue A z:ℂ) • h.eigenbasis z) ∈ A.metricMean.graph := by
  rw [h.eigenbasis_apply,← map_smul,h.metric_diagonal]
  exact h.balanced_graph z

#print axioms occupation_graph
#print axioms eigenbasis_apply
#print axioms eigen_graph
end Strict
end ADM.Gowdy.Operator.Spectrum
