import TorusCanonicalSurfaceStability

/-! # Robustness to finite errors in the two TT tables and the preparation -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

open scoped Classical

variable {P : Apparatus ρ w D} {h : ℝ} {n : ℕ} {η : ℝ}

theorem kick_diff {A B : Table P h} (hη : 0 ≤ η) (ha : ∀ k, ‖A k - B k‖ ≤ η)
    (n : ℕ) (l : ℝ) (x : ↥neutral) :
    ‖tableKick P h n A l x - tableKick P h n B l x‖ ≤
      sensitivity P h n * η * ‖x‖ * |l| := by
  let X := (program P n h (zeroExtend P h A)).val
  let Y := (program P n h (zeroExtend P h B)).val
  refine Kick.bound Y (table_sa P h n A) (LinearIsometry.id : ↥neutral →ₗᵢ[ℂ] ↥neutral)
    x (le_refl |l|) (fun r _ => ?_)
  change ‖(X-Y) (kick r Y x)‖ ≤ _
  refine ((X-Y).le_opNorm _).trans ?_
  rw [kick_norm r (show IsSelfAdjoint Y from table_sa P h n B)]
  exact mul_le_mul_of_nonneg_right (table_diff P h n hη ha) (norm_nonneg _)

private theorem order_bound {A B U V : End} {x y : ↥neutral} {e f : ℝ}
    (hu : U ∈ unitary End) (hv : V ∈ unitary End) (hb : B ∈ unitary End) (hy : ‖y‖=1)
    (hA : ∀ z, ‖A z - U z‖ ≤ e * ‖z‖) (hB : ∀ z, ‖B z - V z‖ ≤ f * ‖z‖) :
    ‖(A*B) y - (U*V) x‖ ≤ e + f + ‖y-x‖ := by
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U (B y)) _).trans ?_
  rw [← map_sub U,Causal.apply_norm hu,add_assoc]
  refine add_le_add ((hA _).trans_eq (by rw [Causal.apply_norm hb,hy,mul_one])) ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V y) _).trans ?_
  rw [← map_sub V]
  exact add_le_add ((hB _).trans_eq (by rw [hy,mul_one])) (Causal.apply_norm hv _).le

theorem report_stable {A B U V : End} {x y : ↥neutral} {e f : ℝ} {ω : ℂ}
    (hq : Causal.Report U V ω x ε) (ha : A ∈ unitary End) (hb : B ∈ unitary End)
    (hy : ‖y‖=1) (hA : ∀ z, ‖A z - U z‖ ≤ e * ‖z‖)
    (hB : ∀ z, ‖B z - V z‖ ≤ f * ‖z‖) :
    Causal.Report A B ω y (ε + 2 * (e + f + ‖y-x‖)) := by
  refine ⟨ha,hb,hq.unit,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((U*V) x) _).trans_lt ?_
  refine (add_le_add (order_bound hq.first hq.second hb hy hA hB)
    (norm_sub_le_norm_sub_add_norm_sub _ (ω • (V*U) x) _)).trans_lt ?_
  rw [← smul_sub,norm_smul,hq.unit,one_mul,norm_sub_rev ((V*U) x)]
  linarith only [hq.gap,order_bound hq.second hq.first ha hy hB hA (x:=x)]

#print axioms kick_diff
#print axioms report_stable
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
