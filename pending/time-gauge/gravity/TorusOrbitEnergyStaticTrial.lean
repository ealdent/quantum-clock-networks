import TorusOrbitEnergyStaticCurvature

/-! # The momentum predictor satisfies the midpoint constraints to quadratic order -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}
open LatticeChart (scalarEq vectorEq)
open LatticeLift (kin flux pair_rate flux_left flux_scale_right)
open TorusMetric (normal bend drift)

abbrev middle (d : ChartState) := ttRay (1/2) d
abbrev trial (u : Atlas s c) (e : Hom) (d : ChartState) :=
  (1/2:ℝ) • u.P (offset e d)

theorem middle_mem (hd : d ∈ domain s a) : middle d ∈ domain s a :=
  ttRay_mem (by norm_num) hd

theorem TaylorJet.change (ht : TaylorJet s a f) :
    JetBound s a 7 (fun d => f (middle d) - f d) := by
  apply ((ht.variation.ray (t:=1/2) (by norm_num)).sub ht.variation).congr
  intros
  simp [deviation,ttRay_mul,middle]

theorem quadratic_kin {A P : ChartState → Tensor R}
    (hA : ∀ i j, JetBound s a 0 (fun d => A d i j))
    (hP : ∀ i j, JetBound s a 7 (fun d => P d i j)) :
    JetBound s a 14 (fun d => kin (A d) (P d) (P d)) := by
  have h₁ := both_jets (A:=A) (B:=P) hA hP
  have h₂ := pair_jets (A:=P) (B:=fun d => both (A d) (P d)) hP h₁
  have h₃ := pair_jets (A:=A) (B:=P) hA hP
  exact h₂.sub ((JetBound.const (half R)).mul (h₃.mul h₃))

theorem trial_scalar (M : Margin u a e) :
    JetBound s a 14 (fun d => scalarEq (u.core (offset e (middle d)))
      ((2/c)*exp (-d.1)) (trial u e d)) := by
  let g := fun d => Quantum.g (u.core (offset e d))
  let P := fun d => u.P (offset e d)
  have hq (i j : I) := offset_q_taylor M i j
  have hp (i j : I) : JetBound s a 7 (fun d => P d i j) := (offset_P M i j).seven (by decide)
  have hu := ((core_w_uniform M.wide).offset M)
  have h₀ := pair_jets (A:=fun d => (g (middle d)).q - (g d).q) (B:=trial u e)
    (fun i j => (hq i j).change) (fun i j => (hp i j).scale _)
  have h₁ := hu.mul (quadratic_kin (A:=fun d => (g d).q) (P:=P)
    (fun i j => (hq i j).uniform) hp)
  have h₂ := (hu.ray (t:=1/2) (by norm_num)).mul
    (quadratic_kin (A:=fun d => (g (middle d)).q) (P:=trial u e)
      (fun i j => (hq i j).uniform.ray (t:=1/2) (by norm_num)) (fun i j => (hp i j).scale _))
  have h₃ := (static_R M).defect
  apply (h₀.sub ((((h₂.sub (h₁.scale (1/2))).sub h₃).exp (-1)).scale (2/c))).congr
  intro d hd
  have he := u.scalar (M.inside hd)
  dsimp only [g,P,halfStep,middle,trial]
  rw [sub_pair,pair_rate _ (u.P _),pair_rate _ (u.P _)]
  apply TorusSpace.eval_ext
  intro x
  have hx := congrArg (eval x) he
  simp only [scalarEq,map_sub,map_smul,map_mul,map_zero,smul_eq_mul,neg_one_mul,
    pair_rate,offset] at hx ⊢
  linear_combination -(1/2) * hx

#print axioms quadratic_kin
#print axioms trial_scalar
end ADM.Quantum.Osgood
