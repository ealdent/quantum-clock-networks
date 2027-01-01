import SliceRod
import TorusMovingInhomogeneous

/-! # A full-field stripe contrast using a rod built from the free momentum -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball Coord weaken frame cutoff project includeFinite)
open TorusAtlas.Clip (Labels Window domain compactSet mem_compactSet compact_subset)
open TorusAtlas.Local (JointAt)
open LatticeCharge (Site)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

/-- Compare coordinate entries in the marked transverse plane. -/
def diagDiff (M : Tensor R) : R := M 1 1 - M 2 2

def pos (d : TorusAtlas.State) : R := diagDiff (frame d.2.1)
def mom (d : TorusAtlas.State) : R := diagDiff (frame d.2.2)

def halfTurn : Point := π • axis 0
def gap (q : R) : R := q - translate halfTurn q

/-- No projections onto a finite set of frequencies. -/
def cross (d : TorusAtlas.State) : ℝ := avg (mom d * gap (pos d))

theorem pos_eq (hd : Ball s u.t d) : pos d = diagDiff (u.X d) := by
  rw [u.X_eq hd]; rfl

theorem mom_eq (hd : Ball s u.t d) : mom d = diagDiff (u.K d) := by
  rw [u.K_eq hd]; rfl

theorem pos_metric (hd : Ball s u.t d) : pos d = exp (-(2*d.1)) • diagDiff (u.q d) := by
  rw [u.decoded_metric hd,pos,diagDiff,diagDiff]
  simp only [Pi.smul_apply,Pi.add_apply,ADM.delta,← smul_sub,add_sub_add_left_eq_sub,
    smul_smul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',one_smul]

/-- The two coordinates are read from the metric and free part of momentum. -/
theorem mom_free (hd : Ball s u.t d) : mom d = exp (2*d.1) • diagDiff (u.P d - u.Z d) := by
  rw [u.decoded_momentum hd,add_sub_cancel_right,mom,diagDiff,diagDiff]
  simp only [Pi.smul_apply,← smul_sub,smul_smul,Real.exp_neg,
    mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]

/-- The two representatives on the compact weakened chart. -/
def weakX (u : Atlas s c) (d : TorusAtlas.State) : R := diagDiff (u.xw d)
def weakK (u : Atlas s c) (d : TorusAtlas.State) : R := diagDiff (u.kw d)

theorem weakX_eq (hd : Ball s u.t d) : weakX u (weaken d) = pos d :=
  (pos_eq hd).symm

theorem weakK_eq (hd : Ball s u.t d) : weakK u (weaken d) = mom d :=
  (mom_eq hd).symm

theorem jointX (hd : Ball s u.t d) : JointAt d (weakX u) := by
  have h (i : I) : JointAt d (fun e => (g (u.cw e)).q i i) :=
    fun x => (u.analytic_record (u.bounds.q i i) hd x).analyticAt
  have he : (fun e => (g (u.cw e)).q 1 1 - (g (u.cw e)).q 2 2) = weakX u := by
    funext e
    have hm : (g (u.cw e)).q = ADM.delta + u.xw e := u.bounds.metric _
    simp only [hm,Pi.add_apply,ADM.delta,add_sub_add_left_eq_sub]
    rfl
  rw [← he]
  exact (h 1).sub (h 2)

theorem jointK (hd : Ball s u.t d) : JointAt d (weakK u) := by
  have h (i : I) : JointAt d (fun e => u.pw e i i - u.zw e i i) :=
    JointAt.sub (u:=fun e => u.pw e i i) (v:=fun e => u.zw e i i)
      (fun x => u.analytic_pw hd x i i) (fun x => u.analytic_zw hd x i i)
  have he (e : TorusAtlas.State) : u.kw e = exp (2*e.1) • (u.pw e - u.zw e) := by
    rw [Atlas.pw,add_sub_cancel_right,smul_smul,Real.exp_neg,
      mul_inv_cancel₀ (Real.exp_pos _).ne',one_smul]
  intro x
  have hr : ContDiffAt ℝ ω (fun y : TorusAtlas.State × Point => exp (2*y.1.1)) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).exp
  simp only [weakK,diagDiff,he,Pi.smul_apply,Pi.sub_apply,← smul_sub,map_smul,smul_eq_mul]
  exact hr.analyticAt.mul (((h 1).sub (h 2)) x)

theorem joint_gap {f : TorusAtlas.State → R} (hf : JointAt d f) : JointAt d (fun e => gap (f e)) := by
  refine hf.sub (v:=fun e => translate halfTurn (f e)) ?_
  intro x
  have he : ContDiffAt ℝ ω (fun y : TorusAtlas.State × Point => (y.1,y.2 + halfTurn)) (d,x) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const)
  exact (hf (x+halfTurn)).comp (f:=fun y : TorusAtlas.State × Point => (y.1,y.2+halfTurn))
    (g:=fun y : TorusAtlas.State × Point => eval y.2 (f y.1)) (x:=(d,x)) he.analyticAt

theorem cross_smooth (hd : Ball s u.t d) : ContDiffAt ℝ 2 cross d := by
  have he := Stripe.smooth_avg ((jointK hd.relaxed).mul (joint_gap (jointX hd.relaxed)))
  apply (he.comp d weaken.contDiff.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hd.nhds] with e h
  simp only [Function.comp_apply,weakX_eq h,weakK_eq h,cross]

#print axioms pos_metric
#print axioms mom_free
#print axioms jointX
#print axioms jointK
#print axioms cross_smooth
end ADM.Slice.Rod.StripeClock
