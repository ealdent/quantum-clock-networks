import SplitThreeBetaFourteen
import SplitThreeWitness

/-! # Exact comparison with the independently discretized structure-function shift -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


open BetaTest
attribute [local irreducible] SplitADM.kinetic SplitADM.potential SplitADM.betaE SplitADM.betaShift

theorem vacuum_beta_part (j : ℕ) :
    vacuum (part 22 (Repeat.act (W.action (normal c) j) (W.action (betaShift 1 c) j))) = 0 := by
  have hb : part 16 (W.action (betaShift 1 c) j) = 0 := by rw [part_eq,jet_sixteen]
  rw [twenty_two (nine j c) hb,map_add,part_eq,part_eq,part_eq,part_eq,
    vac_eight_fourteen _ (W.index_ge j),vac_seven_fifteen,zero_add]

theorem vacuum_beta (j : ℕ) :
    vacuum ((Repeat.act shiftTrace)^[22]
      (Repeat.act (W.action (normal c) j) (W.action (betaShift 1 c) j))) = 0 := by
  rw [undivided (vacuum_beta_part j),mul_zero]

private theorem iter_sub (k : ℕ) (X Y : End) :
    (Repeat.act shiftTrace)^[k] (X-Y) =
      (Repeat.act shiftTrace)^[k] X - (Repeat.act shiftTrace)^[k] Y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,map_sub,Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- Subtracting the separately quantized beta shift leaves the whole three-normal
signal in this vacuum test. -/
theorem vacuum_beta_gap (j : ℕ) :
    vacuum ((Repeat.act shiftTrace)^[22] (Repeat.act (W.action (normal c) j)
      (Repeat.act (W.action (normal 1) j) (W.action (normal c) j) -
        W.action (betaShift 1 c) j))) =
    vacuum ((Repeat.act shiftTrace)^[22] (Repeat.act (W.action (normal c) j)
      (Repeat.act (W.action (normal 1) j) (W.action (normal c) j)))) := by
  rw [map_sub,iter_sub,map_sub,vacuum_beta,sub_zero]

def betaError (j : ℕ) : End := innerPair j - W.action (betaShift 1 c) j

def betaResponse (j : ℕ) : End := Repeat.act (W.action (normal c) j) (betaError j)

theorem beta_response_value (j : ℕ) :
    vacuum ((Repeat.act shiftTrace)^[22] (betaResponse j)) =
      ((22).factorial:ℂ) * -((scale j:ℝ):ℂ) := by
  rw [←normal_value j,betaResponse,betaError,threeNormal,innerPair,vacuum_beta_gap]

theorem beta_response_bottom :
    Tendsto (fun j => (vacuum ((Repeat.act shiftTrace)^[22] (betaResponse j))).re)
      atTop atBot := by
  simpa only [normal_value,beta_response_value] using normal_bottom

theorem beta_error_entries (u v : Repeat.State) :
    Tendsto (fun j => Grid.gram u (betaError j v)) atTop (𝓝 0) := by
  have hg (a b : Repeat.State) : Grid.gram u (a-b) = Grid.gram u a - Grid.gram u b := by
    rw [eq_sub_iff_add_eq,←Grid.gram_add_right,sub_add_cancel]
  have ht := W.metric_response 1 c [] (by simp) u v
  simp only [W.probe,C,B,W.quantum] at ht
  simp only [betaError,LinearMap.sub_apply,hg,innerPair,act_def]
  exact ht

theorem beta_amplified : Amplified betaResponse := amplified beta_response_value

theorem beta_no_limit (A : Wave.Form Wave.Cube.Frequency Slot) :
    ¬ Wave.Converges betaResponse A := beta_amplified.no_limit A

#print axioms beta_error_entries
#print axioms beta_amplified
#print axioms beta_no_limit
#print axioms betaError
#print axioms betaResponse
#print axioms beta_response_value
#print axioms beta_response_bottom
#print axioms vacuum_beta_part
#print axioms vacuum_beta
#print axioms vacuum_beta_gap
end ADM.Split.Three
