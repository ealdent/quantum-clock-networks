import GravInsertionDilationJet

/-! # The physical packet of a pre-quotient directional derivative -/
noncomputable section
namespace ADM.Quantum.GravJoint.Local
open MeasureTheory Filter Polynomial GravStationary GravStationary.Local
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_inj WJ_dense law_pos)
open scoped Topology InnerProductSpace ComplexConjugate
open Stationary (Critical)
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2480
open HalfFock (d B)
open HalfFock.Variance (poly)
open HalfFock.Moments (probeAt poly_probe pairings pairings_ne)
open HalfFock.Insertion (jetRow jet_identity jet_zero)
open TorusSpace

variable (u : Interaction) (r : Critical u) (f : R) (n : ℕ)

private theorem derivative_polynomial (b : Test u) :
    ∃ p : Bivariate, ∀ w : ℝ,
      p.eval (C (w:ℂ)) = poly ((d f ^ n) (surface u r w b)) := by
  refine lift_induction u (fun b => ∃ p : Bivariate, ∀ w : ℝ,
      p.eval (C (w:ℂ)) = poly ((d f ^ n) (surface u r w b))) ?_ ?_ ?_ b
  · intro j q
    refine ⟨monomial j (poly ((d f ^ n) (Stationary.surface u r q))), fun w => ?_⟩
    rw [at_monomial,surface_lift,map_smul,map_smul]
  · rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun w => by rw [eval_add,ha,hb,map_add,map_add,map_add]⟩
  · rintro c _ ⟨a,ha⟩
    exact ⟨c • a,fun w => by rw [eval_smul,ha,map_smul,map_smul,map_smul]⟩

/-- Differentiate the unreduced scalar polynomial, then take the joint packet.
No scalar differentiation on quotient classes is assumed. -/
def derivativePacket (b : Test u) : Space :=
  J (derivative_polynomial u r f n b).choose

theorem derivativePacket_ae (b : Test u) :
    ∀ᵐ t ∂μ, ∀ᵐ w ∂μ, derivativePacket u r f n b t w =
      (poly ((d f ^ n) (surface u r w b))).eval (t:ℂ) := by
  unfold derivativePacket
  filter_upwards [J_eval (derivative_polynomial u r f n b).choose] with t e
  filter_upwards [e] with w h
  rw [h,(derivative_polynomial u r f n b).choose_spec]

/-- Rescaled masked readout. It has a weak limit whenever the incoming action does. -/
def signal (m : ℕ) (U : ℕ → Space) : Space := pairings m • masked m U 0

theorem signal_ae (hf : B f f = 1) (b : Test u) :
    ∀ᵐ t ∂μ, signal n (responses u r f b) t =
      ((weight X t)^n * (t:ℂ)^(2*n)) • derivativePacket u r f (2*n) b t := by
  filter_upwards [response_ae u r f b n 0,derivativePacket_ae u r f (2*n) b,
    Lp.coeFn_smul (pairings n) (masked n (responses u r f b) 0)] with t e h a
  rw [signal,a,Pi.smul_apply]
  apply Lp.ext
  filter_upwards [e,h,Lp.coeFn_smul (pairings n) (masked n (responses u r f b) 0 t),
    Lp.coeFn_smul ((weight X t)^n * (t:ℂ)^(2*n)) (derivativePacket u r f (2*n) b t)]
    with w i j p q
  rw [p,q,Pi.smul_apply,Pi.smul_apply,i,j,smul_eq_mul,smul_eq_mul,
    mul_left_comm,mul_assoc]
  have a' := congrArg (Polynomial.eval (t:ℂ)) (jet_identity hf n (surface u r w b))
  rw [eval_mul,eval_C,eval_mul,eval_pow,eval_X] at a'
  rw [a']

theorem Incoming.signal_weak {ι : Type*} {l : Filter ι} {u : Interaction}
    {r : Critical u} {c : ι → Test u} {V : Bivariate → Space} {f : R}
    (h : Incoming u r l c V) (hf : B f f = 1) (m : ℕ) :
    Weak l (fun i => signal m (responses u r f (c i))) (signal m (rows V)) :=
  (h.jet hf m 0).scale _

#print axioms derivativePacket_ae
#print axioms signal_ae
#print axioms Incoming.signal_weak
end ADM.Quantum.GravJoint.Local
