import JetStatesProject
import JetStatesWeak

/-! # Exact readout of the degree −1/4 potential on a flat metric -/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace Wheeler HJ Half
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1000000

private theorem inverse (f : R) : (g (flat f)).b = delta := by
  have e := (g (flat f)).inverse
  rwa [flat_q,act_delta] at e

private theorem volume (f : R) : (g (flat f)).v = 1 := by
  apply eval_ext
  intro x
  change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
  simp [det,delta]

private theorem trivial_connection (f : R) : (g (flat f)).G = 0 := by
  change levi chart delta (g (flat f)).b = 0
  funext i j k
  simp [levi,firstKind,delta,apply_ite]

private theorem ric (f : R) : ricci chart (g (flat f)).G = 0 := by
  rw [trivial_connection]
  funext i j
  simp [ricci,jac,dT,trace,diag,slice,zero_act,Finset.sum_apply]

private theorem energy (f : R) :
    (g (flat f)).energy ((Interaction.const 0).state (flat f)).rest (minimal 0) =
      gradientEnergy f := by
  have ha (X : Vec R) : applyVec delta X = X := by
    funext i
    simp [applyVec,delta]
  have hz (X : Tensor R) : pair 0 X = 0 := by rw [pair_comm,pair_zero]
  simp only [Metric.energy,Metric.kinetic,Metric.tau,Metric.ric,Metric.normGrad,
    volume,inverse,ric,State.rest,Interaction.state,Interaction.const,minimal,
    constR,flat_phi,map_zero,map_one,hz,pair_zero,pair_outer,ha,mul_zero,
    one_mul,mul_one,zero_add,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [gradientEnergy,gradPair,half,Algebra.smul_def]

theorem subleading_flat (N f : R) :
    region.calculus.value (flat f) (subleading N) = avg (N * gradientEnergy f) := by
  have hv : region.read (flat f) factor = 1 := by
    apply eval_ext
    intro x
    rw [read_factor,volume,map_one,Real.sqrt_one,inv_one]
  have e : subleading N = factor * potentialDensity (Interaction.const 0) 0 N := by
    unfold subleading lapse potentialDensity energyDensity
    ring
  change avg (region.read (flat f) (subleading N)) = _
  rw [e,map_mul,hv,one_mul,read_potential,energy]

#print axioms subleading_flat
end ADM.Quantum.JetStates
