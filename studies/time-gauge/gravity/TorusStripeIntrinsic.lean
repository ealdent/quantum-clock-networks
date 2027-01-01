import TorusStripeJet
import TorusStripeRicci

/-! # The first time derivative of the intrinsic Ricci endomorphism -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Homogeneous (ADMAt)
open EinsteinKinetic (MatJet T_scale size size_cancel scaled_b scaled_connection)
open TorusModuli.Hamilton.Force (fixedScalar local_jet)
open HJ (origin_inverse origin_ricci)

def mixedRicci (z : Q) := act (g z).b (ricci chart (g z).G)

/-- The contraction Rⁱⱼ Rʲᵢ of the intrinsic Ricci tensor. -/
def curvature (z : Q) := diag (act (mixedRicci z) (mixedRicci z))

theorem inverse_exists {F : ℝ → Q} {A : Tensor R}
    (hq : MatJet (fun t => (g (F t)).q) A) :
    ∃ B, MatJet (fun t => (g (F t)).b) B := by
  refine ⟨fun i j => region.velocity (F 0) (metric.b i j) (pack (A,0)),fun i j => ?_⟩
  have he := local_jet hq (metric.b i j)
  simp only [read_b] at he
  exact he

theorem normalized_ricci {F : ℝ → Q} (hf : F 0 = flat 0)
    (hq : MatJet (fun t => (g (F t)).q) (frame (rate p))) :
    MatJet (fun t => mixedRicci (F t)) (crest p) := by
  have hr : MatJet (fun t => ricci chart (g (F t)).G) (crest p) := by
    intro i j
    have he := local_jet hq (ricci region.space metric.G i j)
    simp only [read_ricci,hf,velocity_ricci] at he
    exact he
  obtain ⟨B,hB⟩ := inverse_exists hq
  have hm := hB.mul hr
  rw [hf,origin_ricci,act_zero,origin_inverse,delta_act,zero_add] at hm
  exact hm

theorem undo_normalization (u : Atlas s (-4*H)) (γ : ℝ → State) (t : ℝ) :
    mixedRicci (u.z (γ t)) = Real.exp (2 * -(s+t)) • mixedRicci (normalized u γ t) := by
  rw [mixedRicci,mixedRicci,normalized,scaled_b,scaled_connection,scale_act,
    T_scale,← mul_smul]
  change _ = (size (2 * -(s+t)) * size (-(2 * -(s+t)))) • _
  rw [mul_comm (size _) (size _),size_cancel,one_smul]

variable {γ : ℝ → State} {b : Gauge u}

theorem flat_ricci (hd : Ball s u.t (data s H p)) :
    mixedRicci (u.z (data s H p)) = 0 := by
  rw [mixedRicci,Atlas.z,scaled_connection,core hd,origin_ricci,act_zero]

theorem intrinsic_rate (h : ADMAt b γ 0) (hi : γ 0 = data s H p) (hp : SmallWave p)
    (i j : I) (x : Point) :
    HasDerivAt (fun t => eval x (mixedRicci (u.z (γ t)) i j))
      (Real.exp (-(2*s)) * eval x (crest p i j)) 0 := by
  have hd := h.inside
  rw [hi] at hd
  have hz := normalized_zero hd hi
  have hr := normalized_ricci hz (normalized_jet h hi hp)
  have hv := (hr i j).base.pointwise x
  have he := ((((hasDerivAt_id' (0:ℝ)).const_add s).neg).const_mul 2).exp
  have hdv := he.mul hv
  have h₀ : mixedRicci (normalized u γ 0) = 0 := by
    rw [hz,mixedRicci,origin_ricci,act_zero]
  dsimp only at hdv
  rw [h₀,Pi.zero_apply,Pi.zero_apply,map_zero,mul_zero,zero_add,
    Pi.neg_apply,add_zero,mul_neg] at hdv
  refine hdv.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [undo_normalization u γ t,Pi.smul_apply,Pi.mul_apply,Pi.neg_apply,map_smul,smul_eq_mul]

#print axioms normalized_ricci
#print axioms intrinsic_rate

end ADM.Quantum.TorusAtlas.Stripe
