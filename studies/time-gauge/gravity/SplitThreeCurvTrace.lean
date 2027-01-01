import SplitThreeCurvDegree
import SplitThreeJet

/-! # Exact seventh trace coefficient of the potential -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


variable {n : ℕ} (x : Raw n) (s : Cell n)

private theorem trace_square (i j k : I) :
    Top x s (.mul (.total fun l => gammaE r1 l k l) (gammaE r2 k i j)) 5 0 := by
  have h := (Top.total fun l => (trace_gamma x s r1 l k l).choose_spec).mul
    (trace_gamma x s r2 k i j).choose_spec
  exact Lead.higher h (by decide : 2+2 < 5)

private theorem trace_cross (i j k : I) :
    Top x s (.total fun l => .mul (gammaE r1 k i l) (gammaE r2 l k j)) 5 0 := by
  refine Top.sum0 fun l => ?_
  have h := (trace_gamma x s r1 k i l).choose_spec.mul (trace_gamma x s r2 l k j).choose_spec
  exact Lead.higher h (by decide : 2+2 < 5)

theorem trace_ricci (i j : I) :
    Top x s (ricciE i j) 5
      (∑ k, (read x s (firstDE k k i j) - read x s (firstDE i k j k))) := by
  have h := Top.total fun k => (((trace_gammaD x s k k i j).add
    (trace_square x s i j k)).sub (trace_cross x s i j k)).sub (trace_gammaD x s i k j k)
  simpa only [ricciE,add_zero,sub_zero] using h

def curvature7 : ℝ :=
  -(∑ i, ∑ k, (read x s (firstDE k k i i) - read x s (firstDE i k i k)))

theorem trace_potential : Top x s potential 7 (curvature7 x s) := by
  have z : Top x s (.coeff 0) 7 0 := by
    change Lead (fun _ => TorusSpace.eval (node n s) 0) 7 0
    simp only [map_zero]
    exact (Lead.const 0).higher (by decide)
  have h := z.sub (Top.total fun i => Top.total fun j =>
    (trace_cof x s i j).mul (trace_ricci x s i j))
  simpa [potential,pairE,delta,curvature7] using h

theorem jet_potential_eval : (jetBlock 7 (expand n potential s)).eval x = curvature7 x s := by
  refine jetBlock_eval ?_
  simp only [eval_expand]
  exact trace_potential x s

#print axioms trace_ricci
#print axioms curvature7
#print axioms trace_potential
#print axioms jet_potential_eval
end ADM.Split.Three
