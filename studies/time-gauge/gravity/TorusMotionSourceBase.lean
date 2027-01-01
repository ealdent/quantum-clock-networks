import TorusMotionCoefficient
import TorusMotionBend
import TorusMotionCurvature

/-! # Factoring the lower order part of the scalar constraint -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open TorusAtlas.Clip (Window)
open TorusModuli (Hom)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {f g₀ : R} {X A B : Tensor R} {V : Vec R}
open TorusAtlas.Local (JointAt)
open TorusAtlas (weaken)
open TorusLapse (Cap)
variable {ε : ℝ} {F : Input → R}

open Bend
open LatticeLift (pair_rate)

def lowerSource (u : Atlas s c) (d : Input) :=
  alpha c d.1 • lowDiff u d - pair (u.P (low d)) (waveQ d)

theorem lower_factored (u : Atlas s c) : Factored s (lowerSource u) := by
  obtain ⟨C,hC,hz,he⟩ := lowDiff_factored u
  refine ⟨fun d => alpha c d.1 • C d - u.P (low d),
    fun i j => (joint_alpha (hC i j) c).sub (joint_P u i j).low,?_,?_⟩
  · simp only [hz,low_center,P_center,smul_zero,sub_zero]
  filter_upwards [he] with d hd
  rw [lowerSource,hd,sub_pair,pair_comm (_ • _),pair_rate,pair_comm (waveQ d)]

theorem source_eq (u : Atlas s c) (d : Input) :
    scalarSource u d = lowerSource u d - alpha c d.1 • rho (u.core d) := by
  rw [scalarSource,lowerSource,lowDiff,rho,pair_comm (waveQ d),smul_sub]
  abel

theorem alpha_lip (s c : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s),
    |alpha c p.1.1 - alpha c p.2.1| ≤ K * ‖p.1 - p.2‖ := by
  obtain ⟨K,hk,h⟩ := field_lip (joint_alpha (JointAt.one (a:=center s)) c)
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with p hp
  simpa only [map_sub,map_smul,map_one,smul_eq_mul,mul_one] using hp 0

theorem alpha_bound (s c : ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ d in 𝓝 (center s), |alpha c d.1| ≤ K := by
  have hc : Continuous (fun d : Input => |alpha c d.1|) := by unfold alpha; fun_prop
  refine ⟨|alpha c s|+1,by positivity,?_⟩
  exact ((hc.continuousAt (x:=center s)).eventually (p:=fun r => r < |alpha c s|+1)
    (gt_mem_nhds (lt_add_one |alpha c s|))).mono fun _ h => h.le

theorem G_le_H2 (X : Tensor R) : G X ≤ H2 X :=
  le_trans (le_add_of_nonneg_left (M_nonneg _)) (le_add_of_nonneg_right (J_nonneg _))

theorem H2_nonnegative (X : Tensor R) : 0 ≤ H2 X := (G_nonneg _).trans (G_le_H2 _)

theorem H2_le_size (d : Input) : H2 (waveQ d) ≤ waveSize d :=
  le_add_of_nonneg_right (M_nonneg _)

theorem G_le_size (d : Input) : G (waveQ d) ≤ waveSize d :=
  (G_le_H2 _).trans (H2_le_size _)

theorem G_small (u : Atlas s c) (he : 0 < ε) :
    ∀ᶠ d in 𝓝 (center s), G (waveQ d) ≤ ε := by
  have h0 : 0 < ε/27 := by positivity
  filter_upwards [u.near,q_grad_small u h0] with d hd hq
  have hb (k : I) : M (dT chart k (waveQ d)) ≤ 9*(ε/27) := by
    refine gauge_M_entries fun i j => ?_
    have h : ∀ x, |eval x (chart.d k (waveQ d i j))| ≤ ε/27 := by
      intro x
      have hx := hq x i j k
      rwa [split_metric hd,Pi.add_apply,Pi.add_apply,map_add,low_q_const hd,zero_add] at hx
    simpa only [mul_one,L_one] using L_mul h 1
  apply le_of_sq_le_sq _ he.le
  rw [G_sq_sum]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (M_nonneg _) (hb i) 2).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,I,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [sq_nonneg ε]
#print axioms lower_factored
#print axioms source_eq
#print axioms alpha_lip
#print axioms alpha_bound
#print axioms G_le_H2
#print axioms H2_nonnegative
#print axioms H2_le_size
#print axioms G_le_size
#print axioms G_small

end ADM.Quantum.Motion
