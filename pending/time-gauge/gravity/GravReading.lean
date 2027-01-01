import StationaryDilation
import GravStationarySeparation

/-! # The scalar reading descends and metric dilation fixes the gravitational label -/
noncomputable section
namespace ADM.Quantum.GravStationary
open TorusSpace Wheeler HJ Weight Polynomial
open Stationary (Critical)
open ProfileScale
open HalfFock.Dilation (euler corrected)
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000

variable (u : Interaction) (r : Critical u)

theorem graded (u : Interaction) : Graded (Admits u) := by
  intro a ha
  obtain ⟨d,_,h⟩ := ha.bound
  exact ⟨d,h⟩

def detector := (canonical u).comp
  ((LinearMap.mul ℂ Bivariate (C X)).comp (universal u r))

theorem detector_at (p : Test u) :
    universal u r (detector u r p) = C X * universal u r p := by
  rw [detector,LinearMap.comp_apply,universal_canonical,LinearMap.comp_apply,LinearMap.mul_apply']

theorem detector_fixed (w : ℝ) (p : Test u) :
    physical u r w (detector u r p) = X * physical u r w p := by
  rw [← universal_eval,detector_at,eval_mul,eval_C,universal_eval]

theorem detector_commutes (p : Test u) :
    detector u r (theta u p) = theta u (detector u r p) := by
  simp only [detector,LinearMap.comp_apply,LinearMap.mul_apply',universal_theta]
  rw [mul_left_comm,canonical_theta]

theorem rate_theta (p : Test u) :
    metricRate (graded u) (theta u p) = theta u (metricRate (graded u) p) := by
  rw [theta,rate_step _ _ Chern.weight_zero,Complex.ofReal_zero,zero_smul,zero_add]

theorem rate_lift (n : ℕ) (p : Stationary.Test u) :
    metricRate (graded u) (lift u n p) =
      lift u n (metricRate (Stationary.graded u) p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lift_succ,rate_theta,ih,← lift_succ]


theorem momentum_lift (n : ℕ) (p : Stationary.Test u) :
    momentum (graded u) (lift u n p) =
      lift u n (momentum (Stationary.graded u) p) := by
  simp only [momentum,LinearMap.smul_apply,rate_lift,map_smul]

theorem momentum_at (w : ℝ) (p : Test u) :
    physical u r w (momentum (graded u) p) = coefficient • euler (physical u r w p) := by
  refine lift_induction u (fun q => physical u r w (momentum (graded u) q) =
    coefficient • euler (physical u r w q)) ?_ ?_ ?_ p
  · intro n q
    have e : Stationary.physical u r (momentum (Stationary.graded u) q) =
        coefficient • euler (Stationary.physical u r q) :=
      momentum_euler (Stationary.graded u) _ (Stationary.profile u r) q
    rw [momentum_lift,physical_lift,e,physical_lift,map_smul,smul_comm]
  · intro a b ha hb
    rw [map_add,map_add,ha,hb,map_add,map_add,smul_add]
  · intro c a ha
    rw [map_smul,map_smul,ha,map_smul,map_smul,smul_comm]

private def withCorrection {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P V : Module.End ℂ E) : Module.End ℂ E :=
  P + (coefficient * (1/2:ℂ)) • (LinearMap.id - V)

def conjugate : Module.End ℂ (Test u) :=
  withCorrection (E := ↥(domain (Admits u))) (momentum (graded u)) (detector u r)

private theorem corrected_push {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P V : Module.End ℂ E) (f : E →ₗ[ℂ] ℂ[X]) (p : E)
    (hv : f (V p) = X * f p) (hp : f (P p) = coefficient • euler (f p)) :
    f (withCorrection P V p) = coefficient • corrected (f p) := by
  change f (P p + (coefficient * (1/2:ℂ)) • (p - V p)) = _
  rw [map_add,map_smul,map_sub,hv,hp,HalfFock.Dilation.corrected_apply,sub_mul,one_mul]
  rw [smul_add coefficient (euler _),smul_smul]

theorem conjugate_at (w : ℝ) (p : Test u) :
    physical u r w (conjugate u r p) = coefficient • corrected (physical u r w p) := by
  exact corrected_push (E := ↥(domain (Admits u))) (momentum (graded u)) (detector u r)
    (physical u r w) p (detector_fixed u r w p) (momentum_at u r w p)

theorem conjugate_theta (p : Test u) :
    conjugate u r (theta u p) = theta u (conjugate u r p) := by
  have e (q : Test u) : conjugate u r q =
      (-Complex.I) • metricRate (graded u) q +
        (coefficient * (1/2:ℂ)) • (q - detector u r q) := rfl
  erw [e,e,rate_theta,detector_commutes,map_add (theta u),map_smul (theta u),
    map_smul (theta u),map_sub (theta u)]

private theorem push_bracket {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A V : Module.End ℂ E) (f : E →ₗ[ℂ] ℂ[X])
    (hv : ∀ p, f (V p) = X * f p) (ha : ∀ p, f (A p) = coefficient • corrected (f p))
    (p : E) :
    f (A (V p) - V (A p)) = coefficient • f (V p) := by
  rw [map_sub,ha,hv,hv,ha,corrected_mul,mul_smul_comm,smul_add,add_sub_cancel_right]

theorem physical_bracket (w : ℝ) (p : Test u) :
    physical u r w (conjugate u r (detector u r p) - detector u r (conjugate u r p)) =
      coefficient • physical u r w (detector u r p) := by
  exact push_bracket (E := ↥(domain (Admits u))) (conjugate u r) (detector u r)
    (physical u r w) (detector_fixed u r w) (conjugate_at u r w) p

open HalfFock.Dilation (WJ physicalCore physicalGraph)

def packet (w : ℝ) := WJ.comp (physical u r w)
def rateGraph (w : ℝ) :=
  LinearMap.range ((packet u r w).prod ((packet u r w).comp (conjugate u r)))

theorem graph_eq (w : ℝ) : rateGraph u r w = physicalCore (3/2) := by
  have e (p : Test u) : packet u r w (conjugate u r p) =
      coefficient • WJ (corrected (physical u r w p)) := by
    rw [packet,LinearMap.comp_apply,conjugate_at,map_smul]
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨physical u r w p,Prod.ext rfl (e p).symm⟩
  · rintro _ ⟨q,rfl⟩
    obtain ⟨p,rfl⟩ := physical_surj u r w q
    exact ⟨p,Prod.ext rfl (e p)⟩

theorem generator_graph (w : ℝ) :
    (rateGraph u r w).topologicalClosure = physicalGraph (3/2) := by
  rw [graph_eq]
  rfl

#print axioms graded
#print axioms detector_at
#print axioms detector_fixed
#print axioms detector_commutes
#print axioms rate_theta
#print axioms rate_lift
#print axioms momentum_lift
#print axioms momentum_at
#print axioms conjugate_at
#print axioms conjugate_theta
#print axioms physical_bracket
#print axioms graph_eq
#print axioms generator_graph
end ADM.Quantum.GravStationary
