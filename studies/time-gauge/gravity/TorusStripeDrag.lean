import TorusStripeRate
import ADMCurvature

/-! # The curvature clock has zero first variation along all spatial gauges -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 560000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}

open EinsteinKinetic (MatJet trace_pair trace_sub trace_mul trace_cycle trace_rotate)
open TorusModuli.Hamilton.Force (local_jet sym_jet)
open Wheeler

def density (z : Q) (P : Tensor R) : R :=
  pair P (ricci chart (g z).G) -
    half R * (pair P (g z).q * pair (g z).b (ricci chart (g z).G))

theorem contract_density {w : Tensor R} (hw : Sym w) (z : Q) :
    diag (act (mixedRicci z) (act w (g z).q -
      (half R * diag (act w (g z).q)) • delta)) = density z w := by
  rw [density,mixedRicci,act_sub,act_scale,act_delta,trace_sub,trace_mul,trace_pair _ _ hw,
    trace_pair _ _ (g z).sb,trace_rotate,← act_assoc (g z).q, (g z).reverse,
    delta_act,trace_pair _ _ hw,mul_assoc]

theorem integrand_eq (u : Atlas s (-4*H)) (d : State) :
    integrand u d = H • density (u.z d) (u.W d).P :=
  congrArg (fun t : R => H • t) (contract_density (u.W d).sym (u.z d))

variable {Z : ℝ → Q} {P : ℝ → Tensor R} {X : Vec R}

theorem inverse_drag
    (hq : MatJet (fun t => (g (Z t)).q) (lie chart X (g (Z 0)).q)) :
    MatJet (fun t => (g (Z t)).b) (up chart X (g (Z 0)).b) := by
  let v := pack (lie chart X (g (Z 0)).q,0)
  have e := (region.prolong (Z 0) v).inverse_j metric (g (Z 0))
    (metric_prolongation (Z 0) v) (read_b (Z 0))
  unfold v at e
  rw [project_pack (lie chart X (g (Z 0)).q,0) (lie_sym chart X _ (g (Z 0)).sq),unpack_pack] at e
  intro i j
  have eh := local_jet (u := Z) hq (metric.b i j)
  simp only [read_b] at eh
  have hi := congrFun (congrFun e i) j
  simp only [Prolong.tensor,Wheeler.Region.prolong_apply,jetT] at hi
  rw [(Prod.mk.inj hi).2] at eh
  rw [← (g (Z 0)).inv_rate X]
  exact eh

theorem ricci_drag
    (hq : MatJet (fun t => (g (Z t)).q) (lie chart X (g (Z 0)).q)) :
    MatJet (fun t => ricci chart (g (Z t)).G)
      (lie chart X (ricci chart (g (Z 0)).G)) := by
  have e := LatticeLift.ricci_jet (Z 0) (pack (lie chart X (g (Z 0)).q,0))
  rw [project_pack (lie chart X (g (Z 0)).q,0) (lie_sym chart X _ (g (Z 0)).sq),unpack_pack] at e
  intro i j
  have eh := local_jet (u := Z) hq (ricci region.space metric.G i j)
  simp only [read_ricci] at eh
  have hi := congrFun (congrFun e i) j
  simp only [Prolong.tensor,Wheeler.Region.prolong_apply,jetT] at hi
  rw [(Prod.mk.inj hi).2] at eh
  rw [← (g (Z 0)).ricci_rate chart X]
  exact eh

theorem paired {A B : ℝ → Tensor R} {a b : Tensor R} (ha : MatJet A a) (hb : MatJet B b) :
    JetVariation (fun t => pair (A t) (B t)) (pair a (B 0) + pair (A 0) b) := by
  simp only [pair,← sum_add_distrib]
  exact EinsteinVertex.jet_sum fun i => EinsteinVertex.jet_sum fun j => (ha i j).mul (hb i j)

#print axioms integrand_eq
#print axioms inverse_drag
#print axioms ricci_drag

end ADM.Quantum.TorusAtlas.Stripe
