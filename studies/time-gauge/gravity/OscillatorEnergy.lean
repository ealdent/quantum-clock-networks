import OscillatorClock
import GowdySpectrumExtension

/-! # The unit-lapse generator is essentially self-adjoint and nonnegative -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open ADM.Gowdy.Operator.Friedrichs

def denseEquiv := LinearEquiv.ofInjective embed embed_injective

def energyCore (m : ℝ) : LinearPMap ℂ Space Space :=
  ⟨LinearMap.range embed, (embed.comp (generator m 1)).comp denseEquiv.symm.toLinearMap⟩

theorem energyCore_apply (m : ℝ) (p : P) :
    energyCore m (denseEquiv p) = embed (generator m 1 p) := by
  change embed (generator m 1 (denseEquiv.symm (denseEquiv p))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem energyData {m : ℝ} (hm : 0 < m) : Data (energyCore m) 0 where
  dense := embed_dense
  symm x y := by
    obtain ⟨p,rfl⟩ := denseEquiv.surjective x
    obtain ⟨q,rfl⟩ := denseEquiv.surjective y
    rw [energyCore_apply,energyCore_apply]
    exact (generator_symmetric _ _ _ _).symm
  lower x := by
    obtain ⟨p,rfl⟩ := denseEquiv.surjective x
    rw [energyCore_apply,zero_mul]
    exact generator_positive hm p

def energy {m : ℝ} (hm : 0 < m) := (energyData hm).op

theorem energy_selfAdjoint {m : ℝ} (hm : 0 < m) : IsSelfAdjoint (energy hm) :=
  (energyData hm).op_selfAdjoint

theorem energy_nonnegative {m : ℝ} (hm : 0 < m) (x : (energy hm).domain) :
    0 ≤ (⟪x.val,energy hm x⟫_ℂ).re := by
  simpa only [zero_mul] using (energyData hm).op_lower x

theorem energy_core {m : ℝ} (hm : 0 < m) (p : P) :
    (embed p,embed (generator m 1 p)) ∈ (energy hm).graph := by
  apply LinearPMap.le_graph_of_le (energyData hm).extends_operator
  exact (energyCore m).mem_graph_iff.mpr ⟨denseEquiv p,rfl,energyCore_apply m p⟩

theorem shift_onto {m : ℝ} (hm : 0 < m) (p : P) :
    ∃ q, generator m 1 q + q = p := by
  obtain ⟨n,x,hx,rfl⟩ := decompose p
  refine ⟨∑ j ∈ Finset.range n, ((m:ℂ)*j + 1)⁻¹ • x j,?_⟩
  rw [map_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : (m:ℂ)*i+1 ≠ 0 := by
    exact_mod_cast (show m*(i:ℝ)+1 ≠ 0 by positivity)
  rw [map_smul,(hx i).generator_eigen,←smul_add,show ((m:ℂ)*i) • x i + x i = ((m:ℂ)*i+1) • x i by rw [add_smul,one_smul],inv_smul_smul₀ hn]

theorem inverse_core {m : ℝ} (hm : 0 < m) (p : P) :
    (energyData hm).inverse (embed (generator m 1 p + p)) = embed p := by
  have e := ((energyData hm).graph_iff _ _).mp (energy_core hm p)
  simpa only [map_add,c,sub_zero,Complex.ofReal_one,one_smul] using e

theorem energy_closure {m : ℝ} (hm : 0 < m) :
    (energyCore m).graph.topologicalClosure = (energy hm).graph := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _
    (LinearPMap.le_graph_of_le (energyData hm).extends_operator)
      (energyData hm).op_closed) ?_
  rintro ⟨x,y⟩ he
  let T := (energyData hm).inverse
  have ht : T (y+x) = x := by
    have e := ((energyData hm).graph_iff _ _).mp he
    simpa only [c,sub_zero,Complex.ofReal_one,one_smul] using e
  have hi (z : Space) : (T z,z-T z) ∈ (energyCore m).graph.topologicalClosure := by
    refine embed_dense.induction_on z
      (p:=fun u => (T u,u-T u) ∈ (energyCore m).graph.topologicalClosure)
      ((energyCore m).graph.isClosed_topologicalClosure.preimage
        (T.continuous.prodMk (continuous_id.sub T.continuous))) ?_
    intro p
    obtain ⟨q,rfl⟩ := shift_onto hm p
    rw [show T _ = _ from inverse_core hm q,map_add,add_sub_cancel_right]
    apply (energyCore m).graph.le_topologicalClosure
    exact (energyCore m).mem_graph_iff.mpr ⟨denseEquiv q,rfl,energyCore_apply m q⟩
  simpa only [ht,add_sub_cancel_right] using hi (y+x)

theorem energy_test {m : ℝ} (hm : 0 < m) (x y : Space) :
    (x,y) ∈ (energy hm).graph ↔
      ∀ p, ⟪y,embed p⟫_ℂ = ⟪x,embed (generator m 1 p)⟫_ℂ := by
  rw [energy,(energyData hm).graph_iff,c,sub_zero,Complex.ofReal_one,one_smul]
  constructor
  · intro e p
    have he := (energyData hm).inverse_symm (y+x) (embed (generator m 1 p+p))
    rw [e,inverse_core hm,map_add,inner_add_right,inner_add_left] at he
    exact (add_right_cancel he).symm
  · intro h
    apply ext_inner_right ℂ
    intro v
    refine embed_dense.induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro p
    obtain ⟨q,rfl⟩ := shift_onto hm p
    rw [(energyData hm).inverse_symm,inverse_core hm,map_add,inner_add_right,
      inner_add_left,h]

#print axioms shift_onto
#print axioms energy_selfAdjoint
#print axioms energy_nonnegative
#print axioms energy_closure
#print axioms energy_test
end ADM.Quantum.HalfFock.Oscillator
