import TorusStripeGauge

/-! # Removing the spatially uniform expansion from a physical metric jet -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Homogeneous (ADMAt)
open EinsteinKinetic (MatJet)
open TorusModuli.Hamilton.Force (matJet_of_smooth)
open HJ (rescale rescale_val stretch_neg)
variable {γ : ℝ → State} {b : Gauge u}

def normalized (u : Atlas s (-4*H)) (γ : ℝ → State) (t : ℝ) :=
  rescale (2 * -(s+t)) (u.z (γ t))

theorem normalized_zero (hd : Ball s u.t (data s H p)) (hi : γ 0 = data s H p) :
    normalized u γ 0 = flat 0 := by
  rw [normalized,hi,Atlas.z,show (data s H p).1 = s from rfl,core hd,add_zero]
  apply Subtype.ext
  rw [rescale_val,rescale_val,show 2 * -s = -(2*s) by ring]
  have he := stretch_neg (-(2*s)) (flat 0).val
  rw [neg_neg] at he
  exact he

theorem normalized_q (u : Atlas s (-4*H)) (γ : ℝ → State) (t : ℝ) :
    (g (normalized u γ t)).q = Real.exp (2 * -(s+t)) • u.q (γ t) := rfl

theorem normalized_jet (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p) :
    MatJet (fun t => (g (normalized u γ t)).q) (frame (rate p)) := by
  have hd := h.inside
  rw [hi] at hd
  apply matJet_of_smooth
  · intro i j x
    simp only [normalized_q,Pi.smul_apply,map_smul,smul_eq_mul]
    exact (show ContDiffAt ℝ ∞ (fun y : ℝ × Point => Real.exp (2 * -(s+y.1))) (0,x) by
      fun_prop).mul (h.regular.metric i j x)
  intro i j x
  simp only [normalized_q,Pi.smul_apply,map_smul,smul_eq_mul]
  have he := ((((hasDerivAt_id' (0:ℝ)).const_add s).neg).const_mul 2).exp
  have hv := he.mul (h.metric i j x)
  rw [b.metric_eq,b.advance,hi,show (data s H p).1 = s from rfl,speed hd hp b,Pi.neg_apply,add_zero,
    mul_neg,Real.exp_neg,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,Pi.smul_apply,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hv
  convert hv using 1
  field_simp
  ring

#print axioms normalized_jet

end ADM.Quantum.TorusAtlas.Stripe
