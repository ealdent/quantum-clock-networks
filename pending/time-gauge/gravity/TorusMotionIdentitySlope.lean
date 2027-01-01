import TorusMotionIdentityBase

/-! # The actual metric derivative at fixed symmetric momentum -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Ball Coord frame)
open Real (exp)
variable {s c t : ℝ} {u : Atlas s c} {d : TorusAtlas.State} {z : Q}
  {X A B P : Tensor R}
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 640000

open EinsteinKinetic (MatJet)
open LatticeReduced (pair_jet)
open LatticeLift (pair_rate)
open TorusModuli.Hamilton.Force (sym_jet inverse_jet)

theorem kappa_swap (z : Q) (P B : Tensor R) : kappa z P B = kappa z B P := by
  rw [kappa,kappa,TorusStaticKin.kin_swap z]

theorem kappa_bend (z : Q) (P B : Tensor R) :
    pair B (TorusMetric.bend z P) = 2 * kappa z P B := by
  rw [kappa_swap,TorusMetric.bend,TorusMetric.normal,pair_mul,pair_sub,pair_rate,
    pair_mul,kappa,kin,pair_comm B (g z).q]
  apply eval_ext
  intro x
  simp only [map_mul,map_sub,map_smul,map_ofNat,smul_eq_mul,show eval x (half R) = 1/2 from rfl]
  ring

theorem slopeK_jet {u : ℝ → Q} (hp : Sym P)
    (hq : MatJet (fun t => (g (u t)).q) X) :
    JetVariation (fun t => kappa (u t) P P) (pair X (slopeK (u 0) P)) := by
  have hx := sym_jet (fun t => (g (u t)).sq) hq
  have h₁ := pair_jet (MatJet.const P) (hq.mul ((MatJet.const P).mul hq))
  have h₂ := pair_jet hq (MatJet.const P)
  have h₃ := (inverse_jet hq).mul (h₁.sub ((JetVariation.const (half R)).mul (h₂.mul h₂)))
  have ha : pair P (act X (act P (g (u 0)).q)) = pair X (both P (g (u 0)).q) := by
    rw [both_act,sym_transpose hp,pair_act_right,transpose_act,sym_transpose hp,
      sym_transpose (g _).sq,pair_comm]
  have hb : pair P (act (g (u 0)).q (act P X)) = pair X (both P (g (u 0)).q) := by
    rw [both_act,sym_transpose hp,pair_act,pair_act,sym_transpose (g _).sq,sym_transpose hp,
      pair_comm]
  simp only [zero_pair,pair_zero,zero_act,add_zero,zero_add,zero_mul,pair_add,
    ha,hb,velocity_w,project_pack (X,0) hx,unpack_pack,Symbol.dw_eq] at h₃
  have eq : ∀ q : Q, act (g q).q (act P (g q).q) = both (g q).q P := by
    intro q
    rw [both_act,sym_transpose (g q).sq]
  simp only [eq] at h₃
  convert h₃ using 1
  rw [slopeK,pair_sub,pair_mul,pair_mul,TorusMetric.normal,pair_sub,pair_rate,
    pair_mul,pair_comm P (g (u 0)).q,pair_comm X (g (u 0)).b,kappa,kin]
  apply eval_ext
  intro x
  simp only [map_mul,map_sub,map_add,map_neg,map_smul,smul_eq_mul,
    show eval x (half R) = 1/2 from rfl]
  ring

/-- Removing the linear coefficient gives a true second-order remainder in the
sense that the value and the first variation vanish on the diagonal. -/
theorem restK_zero (z : Q) (P : Tensor R) : restK z z 0 P = 0 := by
  rw [restK,diffK,sub_self,pair_zero,sub_zero]

theorem restK_jet {u : ℝ → Q} (hp : Sym P)
    (hq : MatJet (fun t => (g (u t)).q) X) :
    JetVariation (fun t => restK (u t) (u 0) ((g (u t)).q - (g (u 0)).q) P) 0 := by
  have hm : MatJet (fun t => (g (u t)).q - (g (u 0)).q) X := by
    intro i j
    simpa only [Pi.sub_apply,sub_zero] using (hq i j).sub (JetVariation.const ((g (u 0)).q i j))
  have h₁ := pair_jet (MatJet.const (slopeK (u 0) P)) hm
  have h₂ := ((slopeK_jet hp hq).sub (JetVariation.const (kappa (u 0) P P))).sub h₁
  simpa only [restK,diffK,zero_pair,zero_add,sub_zero,pair_comm X (slopeK (u 0) P),
    sub_self] using h₂

#print axioms restK_zero
#print axioms restK_jet
#print axioms kappa_swap
#print axioms kappa_bend
#print axioms slopeK_jet
end ADM.Quantum.Motion
