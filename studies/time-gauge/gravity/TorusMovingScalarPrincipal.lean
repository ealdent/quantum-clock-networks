import TorusMovingScalarSource
import TorusMovingScalarJet

/-! # The scalar source needed by spatial transport is a consequence of
the two exact scalar equations and the curvature variation estimate. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}

namespace Scalar

theorem principal_eq (hd : Ball s u.t d) (hz : Ball s u.t z) (hr : d.1 = z.1) :
    LinearRic (g (u.core z)).b (displacement d z) -
      pair (principalA u d z) (momentum u d z) =
    (g (u.core z)).w * ((alpha c d.1)⁻¹ • lower u d z -
      ((rho (u.core d) - rho (u.core z)) -
        (g (u.core z)).v * LinearRic (g (u.core z)).b (displacement d z))) := by
  have e : pair (scalarA u d z - (g (u.core z)).q) (momentum u d z) =
      alpha c d.1 • (rho (u.core d) - rho (u.core z)) - lower u d z := by
    rw [sub_pair,scalar_split hd hz hr,source_eq]
    abel
  rw [principalA,scale_pair,LatticeLift.rate_pair,e,smul_sub,
    inv_smul_smul₀ (alpha_ne_zero u.branch _)]
  have h (x : R) : (g (u.core z)).w * ((g (u.core z)).v * x) = x := by
    rw [← mul_assoc,mul_comm (g (u.core z)).w,(g (u.core z)).volume,one_mul]
  simp only [mul_sub,h]
  ring

private theorem combine {a b w : R} {D x : ℝ} (hD : 0 ≤ D)
    (hw : ∀ y, |eval y w| ≤ D) (ha : L a ≤ A*x) (hb : L b ≤ C*x) :
    L (w * (a-b)) ≤ D*(A+C)*x := by
  refine (L_mul hw _).trans
    ((mul_le_mul_of_nonneg_left ((gauge_L_sub _ _).trans (add_le_add ha hb)) hD).trans_eq ?_)
  ring

theorem principal_point {D : ℝ} (hd : Ball s u.t d) (hz : Ball s u.t z)
    (hr : d.1 = z.1) (hρ : RhoPair u d z C η) (hD : 0 ≤ D)
    (hw : ∀ y, |eval y (g (u.core z)).w| ≤ D)
    (ha : |(alpha c d.1)⁻¹| ≤ A) (hl : L (lower u d z) ≤ H1 (displacement d z)) :
    L (LinearRic (g (u.core z)).b (displacement d z) -
        pair (principalA u d z) (momentum u d z)) ≤ D*(A+C)*H1 (displacement d z) := by
  have h₀ : L ((alpha c d.1)⁻¹ • lower u d z) ≤ A*H1 (frame (d.2.1-z.2.1)) := by
    rw [L_smul]
    exact mul_le_mul ha hl (L_nonneg _) ((abs_nonneg _).trans ha)
  have h := combine hD hw h₀ hρ.principal
  rw [principal_eq hd hz hr]
  exact h


theorem principal_near (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 →
      L (LinearRic (g (u.core p.2)).b (displacement p.1 p.2) -
        pair (principalA u p.1 p.2) (momentum u p.1 p.2)) ≤ K*H1 (displacement p.1 p.2) := by
  obtain ⟨C,hC,hρ⟩ := rho_bounds u
  obtain ⟨S,hS,h₁,_⟩ := hρ 1 one_pos
  obtain ⟨D,hD,T,hT,hw⟩ := Rho.field_bounds (joint_w u)
  have ht : ∀ᶠ p in 𝓝 (diagonal s), p.1 ∈ S ∧ p.2 ∈ S ∩ T :=
    (show ∀ᶠ d in 𝓝 (center s), d ∈ S from hS).prod_nhds
      (show ∀ᶠ d in 𝓝 (center s), d ∈ S ∩ T from inter_mem hS hT)
  let A := |(alpha c s)⁻¹|+1
  have ha : 0 < A := by unfold A; positivity
  have hc : Continuous (fun p : Duo => |(alpha c p.1.1)⁻¹|) :=
    ((show Continuous (fun p : Duo => alpha c p.1.1) by unfold alpha; fun_prop).inv₀
      (fun _ => alpha_ne_zero u.branch _)).abs
  have hv : ∀ᶠ p in 𝓝 (diagonal s), |(alpha c p.1.1)⁻¹| ≤ A :=
    ((hc.continuousAt (x:=diagonal s)).eventually (p:=fun r => r < A)
      (gt_mem_nhds (lt_add_one |(alpha c s)⁻¹|))).mono fun _ h => h.le
  refine ⟨D*(A+C),by positivity,?_⟩
  filter_upwards [ht,hv,(lower_factored u).small one_pos,u.near.prod_nhds u.near]
    with p hp hb hl hu hr
  have hlow := hl.1
  rw [one_mul] at hlow
  exact principal_point hu.1 hu.2 hr (h₁ _ hp.1 _ hp.2.1) hD.le
    (hw _ hp.2.2).1 hb hlow

#print axioms principal_point
#print axioms principal_eq
#print axioms principal_near
end Scalar

end ADM.Quantum.Motion.Moving
