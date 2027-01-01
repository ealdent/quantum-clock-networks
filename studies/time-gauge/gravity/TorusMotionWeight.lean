import TorusMotionCoefficient

/-! # Analytic clock rate along the homogeneous projection -/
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

open LatticeLift (pair_rate)

def weight (u : Atlas s c) (d : Input) := exp d.1 * theta u d

theorem denom_field (hd : Ball s u.t d) :
    denom u d = eval 0 (pair delta (scalarTest u (low d))) := by
  have hc (k : I) : chart.d k (pair delta (scalarTest u (low d))) = 0 := by
    rw [pair_delta,diag,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      simp only [scalarTest,low_low,mid_self,Pi.sub_apply,Pi.smul_apply,map_sub,
        Derivation.map_smul,low_q_const hd,low_bend_const hd,smul_zero,sub_zero]
  have hv : eval 0 (pair delta (scalarTest u (low d))) =
      avg (pair delta (scalarTest u (low d))) := by
    have e := congrArg (eval 0) (LatticeShear.gradient_constant hc)
    rwa [map_smul,map_one,smul_eq_mul,mul_one] at e
  have m : avg (3:R) = 3 := by
    rw [show (3:R) = (3:ℝ) • (1:R) by rw [Algebra.smul_def,map_ofNat,mul_one],
      map_smul,avg_one,smul_eq_mul,mul_one]
  rw [hv,scalarTest,low_low,mid_self,pair_sub,pair_comm delta,low_trace hd,
    pair_rate,kappa_bend,two_mul (kappa _ _ _),map_sub,map_smul,map_add,m,smul_eq_mul,denom]
  change _ = 3 - alpha c d.1 * _
  ring

theorem joint_origin (h : JointAt (center s) F) :
    AnalyticAt ℝ (fun d => eval 0 (F d)) (center s) := by
  let a : Input →L[ℝ] Input × Point := (ContinuousLinearMap.id ℝ _).prod 0
  have e : a (center s) = (center s,0) := rfl
  have he : AnalyticAt ℝ (fun z : Input × Point => eval z.2 (F z.1)) (a (center s)) := by
    rw [e]
    exact h 0
  have hh := he.comp (f:=a) (x:=center s) (a.analyticAt _)
  exact hh

theorem denom_analytic (u : Atlas s c) : AnalyticAt ℝ (denom u) (center s) := by
  have hf : JointAt (center s) (fun d => pair delta (scalarTest u (low d))) := by
    apply joint_pair (A:=fun _ => delta) (B:=fun d => scalarTest u (low d))
    · intro i j
      unfold delta
      split
      · exact JointAt.one
      · exact JointAt.zero
    exact fun i j => (joint_scalar u i j).low
  have h := joint_origin hf
  exact h.congr (u.near.mono fun _ hd => (denom_field hd).symm)

theorem weight_bounds (u : Atlas s c) : ∃ C : ℝ, 0 < C ∧
    (∀ᶠ d in 𝓝 (center s), |weight u d| ≤ C) ∧
    ∀ᶠ p in 𝓝 (center s,center s), |weight u p.1 - weight u p.2| ≤ C * ‖p.1-p.2‖ := by
  have ht : ContDiffAt ℝ 1 (weight u) (center s) := by
    have hh := (denom_analytic u).contDiffAt (n:=1)
    exact (show ContDiffAt ℝ 1 (fun d : Input => exp d.1) (center s) by fun_prop).mul
      (contDiffAt_const.div hh (denom_pos (center_ball u)).ne')
  obtain ⟨C,V,hV,hL⟩ := ht.exists_lipschitzOnWith
  let A := |weight u (center s)|+1
  have ha : 0 < A := by unfold A; positivity
  refine ⟨max A C,lt_max_of_lt_left ha,?_,?_⟩
  · have h := ht.continuousAt.abs.eventually (p:=fun r => r < A) (gt_mem_nhds (lt_add_one _))
    exact h.mono fun _ hd => le_max_of_le_left hd.le
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hV hV] with p hp
  have he := hL.dist_le_mul p.1 hp.1 p.2 hp.2
  rw [Real.dist_eq,dist_eq_norm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

#print axioms denom_field
#print axioms joint_origin
#print axioms denom_analytic
#print axioms weight_bounds

end ADM.Quantum.Motion
